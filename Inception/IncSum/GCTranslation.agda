{-# OPTIONS --no-postfix-projections #-}

import Inception.IncSum.Syntax as Syntax using (Ty)
open import Inception.Param.Theory using (Theory)
module Inception.IncSum.GCTranslation (𝕋 : Theory) (ℛ : Syntax.Ty 𝕋) where

open import Inception.IncSum.Syntax 𝕋
open import Inception.Prelude
open import Inception.Rewriting

open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; subst₂; cong; cong₂; sym; dcong₂; trans)

open import Inception.IncSum.GCMachine 𝕋 ℛ as GCM renaming (_→ᶜ_ to _→ᴳ_)
open import Inception.IncSum.Machine 𝕋 ℛ as M renaming (_→ᶜ_ to _→ᴹ_)

open import Inception.IncSum.GCMachineProps 𝕋 ℛ as GCMProps
open import Inception.IncSum.MachineProps 𝕋 ℛ as MProps

open import Data.Vec

--------------------------------------------------------------------------
-- translation of telescope environments into list environments
--------------------------------------------------------------------------

mutual
  gcmcstack-to-mcstack : GCM.MEnv Γ → {π : Γ ⊇ Δ} → (p : WkExt π) → GCM.CStack Δ X → M.CStack X
  gcmcstack-to-mcstack _ _ ◻ = ◻
  gcmcstack-to-mcstack γ p (< M ； p₁ >∷ K) = < M ； gcmenv-to-menv γ p >∷ gcmcstack-to-mcstack γ (wkext-trans p p₁) K

  gcmenv-to-menv : GCM.MEnv Γ → {π : Γ ⊇ Δ} → (p : WkExt π) → M.MEnv Δ
  gcmenv-to-menv ⋄ wkext-id = ⋄
  gcmenv-to-menv (γ · 𝐖) {π = wk-cong π} wkext-id = gcmenv-to-menv γ {π = π} wkext-id · omval-to-mval γ 𝐖
  gcmenv-to-menv (γ · 𝐖) {π = wk-wk π} (wkext-wk p) = gcmenv-to-menv γ p
  gcmenv-to-menv (γ ·﹝ M ╎ p ╎ K ﹞) {π = wk-cong π} wkext-id = let γ₁ = gcmenv-to-menv γ {π = π} wkext-id in γ₁ · jumpᵛ M γ₁ (gcmcstack-to-mcstack γ p K)
  gcmenv-to-menv (γ ·﹝ M ╎ p ╎ K ﹞) {π = wk-wk π} (wkext-wk p₁) = gcmenv-to-menv γ p₁

  omval-to-mval : GCM.MEnv Γ → Val Γ X → M.MVal X
  omval-to-mval γ (Syntax.lam M) = cloᵛ M (gcmenv-to-menv γ WkExt.wkext-id)
  omval-to-mval γ (Syntax.pair V W) = pairᵛ (omval-to-mval γ V) (omval-to-mval γ W)
  omval-to-mval γ (Syntax.inl V) = inlᵛ (omval-to-mval γ V)
  omval-to-mval γ (Syntax.inr V) = inrᵛ (omval-to-mval γ V)
  omval-to-mval γ Syntax.unit = unitᵛ
  omval-to-mval γ (Syntax.param t) = paramᵛ (close-param γ t)
  omval-to-mval (γ · x) (Syntax.var here) = omval-to-mval γ x
  omval-to-mval (γ · x) (Syntax.var (there i)) = omval-to-mval γ (var i)
  omval-to-mval (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (Syntax.var here) = jumpᵛ x (gcmenv-to-menv γ WkExt.wkext-id) (gcmcstack-to-mcstack γ x₁ x₂)
  omval-to-mval (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (Syntax.var (there i)) = omval-to-mval γ (var i)


gcmcstate-to-mcstate : GCM.CState → M.CState
gcmcstate-to-mcstate ⟨ γ ； 𝐖 ╎ p ╎ K ⟩ = ⟨ omval-to-mval γ 𝐖 ╎ gcmcstack-to-mcstack γ p K ⟩
gcmcstate-to-mcstate ⟨ γ ╎ M ╎ p ╎ K ⟩ = ⟨ M ╎ gcmenv-to-menv γ {π = wk-id} wkext-id ╎ gcmcstack-to-mcstack γ p K ⟩

menvext-to-wkmenv : {π : Γ ⊇ Δ} {γ : GCM.MEnv Γ} {δ : GCM.MEnv Δ} → MEnvExt π γ δ → WkMEnv π (gcmenv-to-menv γ wkext-id) (gcmenv-to-menv δ wkext-id)
menvext-to-wkmenv {π = wk-ε} {γ = ⋄} {δ = ⋄} (menv-id γ) = wk-menv-ε
menvext-to-wkmenv {π = wk-cong π} {γ = γ · x} {δ = δ · _} (menv-id γ₁) = wk-menv-id
menvext-to-wkmenv {π = wk-cong π} {γ = γ · x} {δ = δ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞} ()
menvext-to-wkmenv {π = wk-cong π} {γ = γ ·﹝ x ╎ x₁ ╎ x₂ ﹞} {δ = δ · x₃} ()
menvext-to-wkmenv {π = wk-cong π} {γ = γ ·﹝ x ╎ x₁ ╎ x₂ ﹞} {δ = δ ·﹝ _ ╎ _ ╎ _ ﹞} (menv-id γ₁) = wk-menv-id
menvext-to-wkmenv {π = wk-wk π} {γ = γ · x} {δ = ⋄} (menv-wk-omval mx 𝐖) = wk-menv-wk (omval-to-mval γ x) (menvext-to-wkmenv mx)
menvext-to-wkmenv {π = wk-wk π} {γ = γ · x} {δ = δ · x₁} (menv-wk-omval mx 𝐖) = wk-menv-wk (omval-to-mval γ x) (menvext-to-wkmenv mx)
menvext-to-wkmenv {π = wk-wk π} {γ = γ · x} {δ = δ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞} (menv-wk-omval mx 𝐖) = wk-menv-wk (omval-to-mval γ x) (menvext-to-wkmenv mx)
menvext-to-wkmenv {π = wk-wk π} {γ = γ ·﹝ x ╎ x₁ ╎ x₂ ﹞} {δ = ⋄} (menv-wk-jump mx M r K) = wk-menv-wk (jumpᵛ x (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ x₁ x₂)) (menvext-to-wkmenv mx)
menvext-to-wkmenv {π = wk-wk π} {γ = γ ·﹝ x ╎ x₁ ╎ x₂ ﹞} {δ = δ · x₃} (menv-wk-jump mx M r K) = wk-menv-wk (jumpᵛ x (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ x₁ x₂)) (menvext-to-wkmenv mx)
menvext-to-wkmenv {π = wk-wk π} {γ = γ ·﹝ x ╎ x₁ ╎ x₂ ﹞} {δ = δ ·﹝ x₃ ╎ x₄ ╎ x₅ ﹞} (menv-wk-jump mx M r K) = wk-menv-wk (jumpᵛ x (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ x₁ x₂)) (menvext-to-wkmenv mx)

--------------------------------------------------------------------------
---- lemmas for eval→ case

open GCM.EvalGC
open GCM.WkExtSplit
open GCM.DiamondSplit

{-
omval-param : (γ : GCM.MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → (t : Γ ⊢ᵖ) → (omval-to-mval (ψ-gc (eval-gc γ p (param t))) (result (eval-gc γ p (param t)))) ≡ (paramᵛ (GCM.eval-p γ t))
omval-param ⋄ wkext-id t = refl
omval-param (γ · x) wkext-id t = refl
omval-param (γ · x) (wkext-wk p) t = refl
omval-param (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) wkext-id t = refl
omval-param (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (wkext-wk p) t = refl
-}

param-mem-mval-eq : {Γ : Ctx} → (γ : GCM.MEnv Γ) → (i : Γ ∋ `𝓅) → close-param γ (Param.pvar i) ≡ unparam (omval-to-mval γ (var i))
param-mem-mval-eq (γ · x) (there i) = param-mem-mval-eq γ i
param-mem-mval-eq (γ · Syntax.var i) here = param-mem-mval-eq γ i
param-mem-mval-eq (γ · Syntax.param t) here = refl
param-mem-mval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) = param-mem-mval-eq γ i

mutual
  sub-p-ε-eq : (t : Param ε) → t ≡ ((sub-p {P = MVal}) unparam Sub.sub-ε t)
  sub-p-ε-eq (pop o v) = cong (pop o) (sub-ps-ε-eq v)

  sub-ps-ε-eq : {n : ℕ} → (v : Vec (Param ε) n) → v ≡ ((sub-ps {P = MVal}) unparam Sub.sub-ε v)
  sub-ps-ε-eq [] = refl
  sub-ps-ε-eq (t ∷ v) = cong₂ _∷_ (sub-p-ε-eq t) (sub-ps-ε-eq v)

mutual
  param-vec-mval-eq : (γ : GCM.MEnv Γ) → {n : ℕ} → (v : Vec (Param Γ) n) → (close-vec γ v) ≡ (sub-ps unparam (menv-sub (gcmenv-to-menv γ WkExt.wkext-id)) v)
  param-vec-mval-eq γ [] = refl
  param-vec-mval-eq γ (t ∷ v) = cong₂ _∷_ (param-mval-eq γ t) (param-vec-mval-eq γ v)

  param-mval-eq : (γ : GCM.MEnv Γ) → (t : Param Γ) → (close-param γ t) ≡ (sub-p unparam (menv-sub (gcmenv-to-menv γ WkExt.wkext-id)) t)
  param-mval-eq ⋄ (pop o v) = cong (pop o) (sub-ps-ε-eq v)
  param-mval-eq (γ · V) (pvar (there i)) = param-mval-eq γ (pvar i)
  param-mval-eq (γ · V) (pop o v) = cong (pop o) (param-vec-mval-eq (γ · V) v)
  param-mval-eq (γ · Syntax.var i) (pvar here) = param-mem-mval-eq γ i
  param-mval-eq (γ · Syntax.param t) (pvar here) = refl
  param-mval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (pvar (there i)) = param-mval-eq γ (pvar i)
  param-mval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (pop o v) = cong (pop o) (param-vec-mval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) v)

omval-param : (γ : GCM.MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → (t : Γ ⊢ᵖ) → (omval-to-mval (ψ-gc (eval-gc γ p (param t))) (result (eval-gc γ p (param t)))) ≡ (M.eval (param t) (gcmenv-to-menv γ wkext-id))
omval-param ⋄ wkext-id (pop o v) = cong paramᵛ (param-mval-eq ⋄ (Param.pop o v))
omval-param (γ · V) wkext-id (pvar i) = cong paramᵛ (param-mval-eq (γ · V) (Param.pvar i))
omval-param (γ · V) wkext-id (pop o v) = cong paramᵛ (param-mval-eq (γ · V) (Param.pop o v))
omval-param (γ · V) (wkext-wk p) (pvar i) = cong paramᵛ (param-mval-eq (γ · V) (Param.pvar i))
omval-param (γ · V) (wkext-wk p) (pop o v) = cong paramᵛ (param-mval-eq (γ · V) (Param.pop o v))
omval-param (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) wkext-id (pvar i) = cong paramᵛ (param-mval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (Param.pvar i))
omval-param (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) wkext-id (pop o v) = cong paramᵛ (param-mval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (Param.pop o v))
omval-param (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (wkext-wk p) (pvar i) = cong paramᵛ (param-mval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (Param.pvar i))
omval-param (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (wkext-wk p) (pop o v) = cong paramᵛ (param-mval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (Param.pop o v))

omval-param-eval : (γ : GCM.MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → (t : Γ ⊢ᵖ) → (omval-to-mval γ (GCM.eval γ (param t))) ≡ (M.eval (param t) (gcmenv-to-menv γ wkext-id))
omval-param-eval ⋄ wkext-id (pop o v) = cong paramᵛ (param-mval-eq ⋄ (Param.pop o v))
omval-param-eval (γ · V) wkext-id (pvar i) = cong paramᵛ (param-mval-eq (γ · V) (Param.pvar i))
omval-param-eval (γ · V) wkext-id (pop o v) = cong paramᵛ (param-mval-eq (γ · V) (Param.pop o v))
omval-param-eval (γ · V) (wkext-wk p) (pvar i) = cong paramᵛ (param-mval-eq (γ · V) (Param.pvar i))
omval-param-eval (γ · V) (wkext-wk p) (pop o v) = cong paramᵛ (param-mval-eq (γ · V) (Param.pop o v))
omval-param-eval (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) wkext-id (pvar i) = cong paramᵛ (param-mval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (Param.pvar i))
omval-param-eval (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) wkext-id (pop o v) = cong paramᵛ (param-mval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (Param.pop o v))
omval-param-eval (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (wkext-wk p) (pvar i) = cong paramᵛ (param-mval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (Param.pvar i))
omval-param-eval (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (wkext-wk p) (pop o v) = cong paramᵛ (param-mval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (Param.pop o v))

param-eq : (t : Param ε) → close-param ⋄ t ≡ t
param-eq (pop o x) = refl

param-vec-eq : {n : ℕ} → (v : Vec (Param ε) n) → close-vec ⋄ v ≡ v
param-vec-eq [] = refl
param-vec-eq (t ∷ v) = cong₂ _∷_ (param-eq t) (param-vec-eq v)

param-close-comm : {Γ : Ctx} → (γ : GCM.MEnv Γ) → (o : Theory.Op 𝕋) → {n : ℕ} → (v : Vec (Param Γ) (Theory.ar 𝕋 o)) → Param.pop o (close-vec γ v) ≡ close-param γ (Param.pop o v)
param-close-comm ⋄ o v rewrite param-vec-eq v = refl
param-close-comm (γ · x) o v = refl
param-close-comm (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) o v = refl

mutual
  vec-wk-drop₁ : (𝐕 : Val Γ Y) → {n : ℕ} → (v : Vec (Param Δ) n) → (π : Γ ⊇ Δ) → (γ : GCM.MEnv Γ) → (close-vec (γ · 𝐕) (wk-ps (Wk.wk-wk π) v)) ≡ (close-vec γ (wk-ps π v))
  vec-wk-drop₁ 𝐕 [] π γ = refl
  vec-wk-drop₁ 𝐕 (t ∷ v) π γ = cong₂ _∷_ (param-wk-drop₁ 𝐕 t π γ) (vec-wk-drop₁ 𝐕 v π γ)

  param-wk-drop₁ : (𝐕 : Val Γ Y) → (c : Param Δ) → (π : Γ ⊇ Δ) → (γ : GCM.MEnv Γ) → (close-param (γ · 𝐕) (wk-p (Wk.wk-wk π) c)) ≡ (close-param γ (wk-p π c))
  param-wk-drop₁ 𝐕 (pvar i) π γ = refl
  param-wk-drop₁ 𝐕 (pop o v) π γ rewrite vec-wk-drop₁ 𝐕 v π γ | sym (param-close-comm γ o {n = Theory.ar 𝕋 o} (wk-ps π v)) = refl

  vec-wk-drop₂ : (M : (Γ ∙ `𝓅) ⊢ᶜ Y) → {ρ : Γ ⊇ Ψ} → (r : WkExt ρ) → (K : GCM.CStack Ψ Y) → {n : ℕ} → (v : Vec (Param Δ) n) → (π : Γ ⊇ Δ) → (γ : GCM.MEnv Γ)
                → close-vec (γ ·﹝ M ╎ r ╎ K ﹞) (wk-ps (Wk.wk-wk π) v) ≡ close-vec γ (wk-ps π v)
  vec-wk-drop₂ M r K [] π γ = refl
  vec-wk-drop₂ M r K (x ∷ v) π γ = cong₂ _∷_ (param-wk-drop₂ M r K x π γ) (vec-wk-drop₂ M r K v π γ)

  param-wk-drop₂ : (M : (Γ ∙ `𝓅) ⊢ᶜ Y) → {ρ : Γ ⊇ Ψ} → (r : WkExt ρ) → (K : GCM.CStack Ψ Y) → (c : Param Δ) → (π : Γ ⊇ Δ) → (γ : GCM.MEnv Γ)
                → close-param (γ ·﹝ M ╎ r ╎ K ﹞) (wk-p (Wk.wk-wk π) c) ≡ close-param γ (wk-p π c)
  param-wk-drop₂ M r K (pvar i) π γ = refl
  param-wk-drop₂ M r K (pop o v) π γ rewrite vec-wk-drop₂ M r K v π γ | sym (param-close-comm γ o {n = Theory.ar 𝕋 o} (wk-ps π v)) = refl

omval-p-drop₁ : (𝐕 : Val Γ Y) → (𝐖 : Val Δ `𝓅) → (π : Γ ⊇ Δ) → (γ : GCM.MEnv Γ)
              → (omval-to-mval (γ · 𝐕) (wk-val (Wk.wk-wk π) 𝐖)) ≡ (omval-to-mval γ (wk-val π 𝐖))
omval-p-drop₁ 𝐕 (var i) π γ = refl
omval-p-drop₁ 𝐕 (param c) π γ = cong paramᵛ (param-wk-drop₁ 𝐕 (wk-p π c) wk-id γ)

omval-p-drop₂ : (M : (Γ ∙ `𝓅) ⊢ᶜ Y) → {ρ : Γ ⊇ Ψ} → (r : WkExt ρ) → (K : GCM.CStack Ψ Y) → (𝐖 : Val Δ `𝓅) → (π : Γ ⊇ Δ) → (γ : GCM.MEnv Γ)
                → (omval-to-mval (γ ·﹝ M ╎ r ╎ K ﹞) (wk-val (Wk.wk-wk π) 𝐖)) ≡ (omval-to-mval γ (wk-val π 𝐖))
omval-p-drop₂ M r K (Syntax.var i) π γ = refl
omval-p-drop₂ M r K (Syntax.param t) π γ = cong paramᵛ (param-wk-drop₂ M r K t π γ)

omval-p-val-lookup : (γ : GCM.MEnv Γ) → (i : Γ ∋ `𝓅) → omval-to-mval γ (GCM.lookup i γ) ≡ M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)
omval-p-val-lookup (γ · V) (there i) = trans (omval-p-drop₁ V (GCM.lookup i γ) wk-id γ) (omval-p-val-lookup γ i)
omval-p-val-lookup (γ · Syntax.var i) here = refl
omval-p-val-lookup (γ · Syntax.param t) here =
  let
    goal : paramᵛ (close-param (γ · param t) (wk-p (Wk.wk-wk wk-id) t)) ≡ paramᵛ (close-param γ t)
    goal = cong paramᵛ (param-wk-drop₁ (param t) t wk-id γ)
  in
  goal
omval-p-val-lookup (γ ·﹝ M ╎ r ╎ K ﹞) (there i) =
  let
    IH = omval-p-val-lookup γ i
    goal : omval-to-mval (γ ·﹝ M ╎ r ╎ K ﹞) (wk-val (Wk.wk-wk wk-id) (GCM.lookup i γ)) ≡ M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)
    goal = trans (omval-p-drop₂ M r K (GCM.lookup i γ) wk-id γ) IH
  in
  goal

omval-l-drop₁ : (𝐕 : Val Γ Y) → (𝐖 : Val Δ `ℓ) → (π : Γ ⊇ Δ) → (γ : GCM.MEnv Γ)
              → (omval-to-mval (γ · 𝐕) (wk-val (Wk.wk-wk π) 𝐖)) ≡ (omval-to-mval γ (wk-val π 𝐖))
omval-l-drop₁ V (var i) π γ = refl

omval-l-drop₂ : (M : (Γ ∙ `𝓅) ⊢ᶜ Y) → {ρ : Γ ⊇ Ψ} → (r : WkExt ρ) → (K : GCM.CStack Ψ Y) → (𝐖 : Val Δ `ℓ) → (π : Γ ⊇ Δ) → (γ : GCM.MEnv Γ)
                → (omval-to-mval (γ ·﹝ M ╎ r ╎ K ﹞) (wk-val (Wk.wk-wk π) 𝐖)) ≡ (omval-to-mval γ (wk-val π 𝐖))
omval-l-drop₂ M r K (var i) π γ = refl

omval-l-val-lookup : (γ : GCM.MEnv Γ) → (i : Γ ∋ `ℓ) → omval-to-mval γ (GCM.lookup i γ) ≡ M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)
omval-l-val-lookup (γ · V) (there i) = trans (omval-l-drop₁ V (GCM.lookup i γ) wk-id γ) (omval-l-val-lookup γ i)
omval-l-val-lookup (γ · Syntax.var i) here = refl
omval-l-val-lookup (γ ·﹝ M ╎ p ╎ K ﹞) here = refl
omval-l-val-lookup (γ ·﹝ M ╎ p ╎ K ﹞) (there i) = trans (omval-l-drop₂ M p K (GCM.lookup i γ) wk-id γ) (omval-l-val-lookup γ i)

omval-p-val-eval : (γ : GCM.MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → (W : Γ ⊢ᵛ `𝓅) → (omval-to-mval γ (GCM.eval γ W)) ≡ (M.eval W (gcmenv-to-menv γ wkext-id))
omval-p-val-eval γ p (var i) = omval-p-val-lookup γ i
omval-p-val-eval γ p (param t) = omval-param-eval γ p t

omval-var-param : (γ : GCM.MEnv Γ) → (i : Γ ∋ `𝓅) → M.unparam (omval-to-mval γ (var i)) ≡ M.unparam (sub-mem (M.menv-sub (gcmenv-to-menv γ {π = wk-id} wkext-id)) i)
omval-var-param (γ · 𝐖) here = refl
omval-var-param (γ · 𝐖) (there i) = omval-var-param γ i
omval-var-param (γ ·﹝ M ╎ p ╎ K ﹞) (there i) = omval-var-param γ i

lookup-param-comm : (γ : GCM.MEnv Γ) → (i : Γ ∋ `𝓅) → GCM.lookup-param γ i ≡ M.unparam (sub-mem (M.menv-sub (gcmenv-to-menv γ {π = wk-id} wkext-id)) i)
lookup-param-comm ⋄ ()
lookup-param-comm (γ · 𝐖) (there i) = lookup-param-comm γ i
lookup-param-comm (γ · var i) here = trans (lookup-param-comm γ i) (sym (omval-var-param γ i))
lookup-param-comm (γ · param c) here = refl
lookup-param-comm (γ ·﹝ M ╎ p ╎ K ﹞) (there i) = lookup-param-comm γ i

{-
mutual
  eval-p-comm : (γ : GCM.MEnv Γ) → (t : Γ ⊢ᵖ) → GCM.eval-p γ t ≡ sub-p M.unparam (M.menv-sub (gcmenv-to-menv γ {π = wk-id} wkext-id)) t
  eval-p-comm γ (pvar i) = lookup-param-comm γ i
  eval-p-comm γ (pop o ts) = cong (pop o) (eval-ps-comm γ ts)

  eval-ps-comm : (γ : GCM.MEnv Γ) → {n : ℕ} → (ts : Vec (Γ ⊢ᵖ) n) → GCM.eval-ps γ ts ≡ sub-ps M.unparam (M.menv-sub (gcmenv-to-menv γ {π = wk-id} wkext-id)) ts
  eval-ps-comm γ [] = refl
  eval-ps-comm γ (t ∷ ts) = cong₂ _∷_ (eval-p-comm γ t) (eval-ps-comm γ ts)
-}

omval-unit : (γ : GCM.MEnv Γ) → (W : Val Γ `𝟙) → omval-to-mval γ W ≡ unitᵛ
omval-unit γ unit = refl
omval-unit (γ · 𝐖) (var here) = omval-unit γ 𝐖
omval-unit (γ · 𝐖) (var (there i)) = omval-unit γ (var i)
omval-unit (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (var (there i)) = omval-unit γ (var i)

omval-inl : (γ : GCM.MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → (V : Γ ⊢ᵛ X) → omval-to-mval (EvalGC.ψ-gc (eval-gc γ p (inl {Y = Y} V))) (EvalGC.result (eval-gc γ p (inl V))) ≡ omval-to-mval (EvalGC.ψ-gc (eval-gc γ p V)) (inl (EvalGC.result (eval-gc γ p V)))
omval-inl ⋄ wkext-id V = refl
omval-inl (γ · x) wkext-id V = refl
omval-inl (γ · x) (wkext-wk p) V = refl
omval-inl (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) wkext-id V = refl
omval-inl (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (wkext-wk p) V = refl

omval-inr : (γ : GCM.MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → (V : Γ ⊢ᵛ Y) → omval-to-mval (EvalGC.ψ-gc (eval-gc γ p (inr {X = X} V))) (EvalGC.result (eval-gc γ p (inr V))) ≡ omval-to-mval (EvalGC.ψ-gc (eval-gc γ p V)) (inr (EvalGC.result (eval-gc γ p V)))
omval-inr ⋄ wkext-id V = refl
omval-inr (γ · x) wkext-id V = refl
omval-inr (γ · x) (wkext-wk p) V = refl
omval-inr (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) wkext-id V = refl
omval-inr (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (wkext-wk p) V = refl

omval-wk-drop₁ : (𝐕 : Val Γ Y) → (𝐖 : Val Δ X) → (π : Γ ⊇ Δ) → (γ : GCM.MEnv Γ)
                → WkMVal (omval-to-mval (γ · 𝐕) (wk-val (Wk.wk-wk π) 𝐖)) (omval-to-mval γ (wk-val π 𝐖))
omval-wk-drop₁ 𝐕 unit π γ = wk-unitᵛ
omval-wk-drop₁ 𝐕 (pair 𝐖₁ 𝐖₂) π γ = wk-pairᵛ (omval-wk-drop₁ 𝐕 𝐖₁ π γ) (omval-wk-drop₁ 𝐕 𝐖₂ π γ)
omval-wk-drop₁ 𝐕 (inl 𝐖) π γ = wk-inlᵛ (omval-wk-drop₁ 𝐕 𝐖 π γ)
omval-wk-drop₁ 𝐕 (inr 𝐖) π γ = wk-inrᵛ (omval-wk-drop₁ 𝐕 𝐖 π γ)
omval-wk-drop₁ 𝐕 (lam M) π γ = wk-cloᵛ (wk-wk wk-id) (wk-comp-id-β (wk-comp (wk-cong (Wk.wk-wk π)) M)) (wk-menv-wk (omval-to-mval γ 𝐕) wk-menv-id)
omval-wk-drop₁ 𝐕 (var i) π γ = wk-mval-id
omval-wk-drop₁ 𝐕 (param c) π γ rewrite param-wk-drop₁ 𝐕 (wk-p π c) wk-id γ = wk-paramᵛ

omval-wk-drop₂ : (M : (Γ ∙ `𝓅) ⊢ᶜ Y) → {ρ : Γ ⊇ Ψ} → (r : WkExt ρ) → (K : GCM.CStack Ψ Y) → (𝐖 : Val Δ X) → (π : Γ ⊇ Δ) → (γ : GCM.MEnv Γ)
                → WkMVal (omval-to-mval (γ ·﹝ M ╎ r ╎ K ﹞) (wk-val (Wk.wk-wk π) 𝐖)) (omval-to-mval γ (wk-val π 𝐖))
omval-wk-drop₂ M r K unit π γ = wk-unitᵛ
omval-wk-drop₂ M r K (param c) π γ rewrite param-wk-drop₂ M r K (wk-p π c) wk-id γ = wk-paramᵛ
omval-wk-drop₂ M r K (pair 𝐕 𝐖) π γ = wk-pairᵛ (omval-wk-drop₂ M r K 𝐕 π γ) (omval-wk-drop₂ M r K 𝐖 π γ)
omval-wk-drop₂ M r K (inl 𝐕) π γ = wk-inlᵛ (omval-wk-drop₂ M r K 𝐕 π γ)
omval-wk-drop₂ M r K (inr 𝐕) π γ = wk-inrᵛ (omval-wk-drop₂ M r K 𝐕 π γ)
omval-wk-drop₂ M r K (lam N) π γ = wk-cloᵛ (Wk.wk-wk wk-id) refl (wk-menv-wk (jumpᵛ M (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ r K)) wk-menv-id)
omval-wk-drop₂ M r K (var i) π γ = wk-mval-id

omval-wk : (𝐖 : Val Δ X) → {π : Γ ⊇ Δ} → {γ : GCM.MEnv Γ} → {δ : GCM.MEnv Δ} → MEnvExt π γ δ
           → WkMVal (omval-to-mval γ (wk-val π 𝐖)) (omval-to-mval δ 𝐖)
omval-wk 𝐖 (menv-id γ) rewrite wk-val-id-β 𝐖 = wk-mval-id
omval-wk 𝐖 {π = (wk-wk π)} {γ = γ · _} {δ = δ} (menv-wk-omval mx 𝐕) = wk-mval-trans (omval-wk-drop₁ 𝐕 𝐖 π γ) (omval-wk 𝐖 mx)
omval-wk 𝐖 {π = (wk-wk π)} {γ = γ ·﹝ M ╎ r ╎ K ﹞} {δ = δ} (menv-wk-jump mx M r K) = wk-mval-trans (omval-wk-drop₂ M r K 𝐖 π γ) (omval-wk 𝐖 mx)

lookup-next-eq : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → (M.lookup i (gcmenv-to-menv γ {π = wk-id} wkext-id)) ≡ (M.lookup here (gcmenv-to-menv (γ · var i) {π = wk-id} wkext-id))
lookup-next-eq ⋄ ()
lookup-next-eq (γ · x) here = refl
lookup-next-eq (γ · x) (there i) = lookup-next-eq γ i
lookup-next-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here = refl
lookup-next-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) = lookup-next-eq γ i


lookup-omval-eq : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → (𝐖 : Val Γ Y) →
                    (omval-to-mval (γ · 𝐖) (wk-val (lookup-ctx-wk γ i 𝐖) (result (lookup-gc γ wkext-id i))))
                  ≡ (omval-to-mval (ψ-gc (lookup-gc (γ · 𝐖) wkext-id (there i))) (result (lookup-gc (γ · 𝐖) wkext-id (there i))))
lookup-omval-eq ⋄ () 𝐖
lookup-omval-eq (γ · x) here 𝐖 = refl
lookup-omval-eq (γ · x) (there i) 𝐖 = refl
lookup-omval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here 𝐖 = refl
lookup-omval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) 𝐖 = refl


lookup-omval-label-eq : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → (M : (Γ ∙ `𝓅) ⊢ᶜ Y) → {ρ : Γ ⊇ Δ} → (r : WkExt ρ) → (K : GCM.CStack Δ Y) →
                      (omval-to-mval (γ ·﹝ M ╎ r ╎ K ﹞) (wk-val (lookup-ctx-label-wk γ i M r K) (result (lookup-gc γ wkext-id i))))
                    ≡ (omval-to-mval (ψ-gc (lookup-gc (γ ·﹝ M ╎ r ╎ K ﹞) wkext-id (there i))) (result (lookup-gc (γ ·﹝ M ╎ r ╎ K ﹞) wkext-id (there i))))
lookup-omval-label-eq ⋄ () M r K
lookup-omval-label-eq (γ · x) here M r K = refl
lookup-omval-label-eq (γ · x) (there i) M r K = refl
lookup-omval-label-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here M r K = refl
lookup-omval-label-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) M r K = refl


lookup-gc-wk : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → {π : Γ ⊇ Δ} → (p : WkExt π)
          → WkMVal (omval-to-mval (ψ-gc (lookup-gc γ p i)) (result (lookup-gc γ p i))) (M.lookup i (gcmenv-to-menv γ {π = wk-id} wkext-id))
lookup-gc-wk ⋄ () p
lookup-gc-wk (γ · 𝐖) here wkext-id =
  let
    goal : WkMVal (omval-to-mval (γ · 𝐖) (wk-val (Wk.wk-wk wk-id) 𝐖)) (omval-to-mval γ 𝐖)
    goal = omval-wk 𝐖 (menv-wk-omval (menv-id γ) 𝐖)
  in
  goal
lookup-gc-wk (γ · unit) here (wkext-wk p) = wk-unitᵛ
lookup-gc-wk (γ · (param c)) here (wkext-wk p) = wk-paramᵛ
lookup-gc-wk (γ · (inl V)) here (wkext-wk p) = wk-inlᵛ wk-mval-id
lookup-gc-wk (γ · (inr V)) here (wkext-wk p) = wk-inrᵛ wk-mval-id
lookup-gc-wk (γ · pair 𝐕 𝐖) here (wkext-wk p) = wk-pairᵛ wk-mval-id wk-mval-id
lookup-gc-wk (γ · lam M) here (wkext-wk p) = wk-mval-id
lookup-gc-wk (γ · var i) here (wkext-wk p) rewrite sym (lookup-next-eq γ i) = lookup-gc-wk γ i p
lookup-gc-wk (γ · 𝐖) (there i) {π = wk-cong π} wkext-id =
  let
    lhs = Ψ-gc (lookup-gc γ {π = π} wkext-id i)
    rhs = Ψ-gc (lookup-gc (γ · 𝐖) {π = wk-cong π} wkext-id (there i))

    IH   : WkMVal (omval-to-mval (ψ-gc (lookup-gc γ wkext-id i)) (result (lookup-gc γ wkext-id i))) (M.lookup (there i) (gcmenv-to-menv γ wkext-id · omval-to-mval γ 𝐖))
    IH = lookup-gc-wk γ i {π = π} wkext-id

    c : WkMVal (omval-to-mval (γ · 𝐖) (wk-val (lookup-ctx-wk γ i 𝐖) (result (lookup-gc γ wkext-id i)))) (omval-to-mval (ψ-gc (lookup-gc γ wkext-id i)) (result (lookup-gc γ wkext-id i)))
    c = omval-wk (result (lookup-gc γ wkext-id i)) (lookup-gc-menvext γ i 𝐖)

    d : WkMVal (omval-to-mval (ψ-gc (lookup-gc (γ · 𝐖) {π = wk-cong π} wkext-id (there i))) (result (lookup-gc (γ · 𝐖) {π = wk-cong π} wkext-id (there i))))      (omval-to-mval (ψ-gc (lookup-gc γ {π = π} wkext-id i)) (result (lookup-gc γ wkext-id i)))
    d = subst (λ x → WkMVal x (omval-to-mval (ψ-gc (lookup-gc γ {π = π} wkext-id i)) (result (lookup-gc γ wkext-id i)))) (lookup-omval-eq γ i 𝐖) c

    goal : WkMVal (omval-to-mval (ψ-gc (lookup-gc (γ · 𝐖) {π = wk-cong π} wkext-id (there i))) (result (lookup-gc (γ · 𝐖) {π = wk-cong π} wkext-id (there i)))) (M.lookup (there i) (gcmenv-to-menv γ wkext-id · omval-to-mval γ 𝐖))
    goal = wk-mval-trans d IH
  in
  goal

lookup-gc-wk (γ · unit) (there i) (wkext-wk p) = lookup-gc-wk γ i p
lookup-gc-wk (γ · (param c)) (there i) (wkext-wk p) = lookup-gc-wk γ i p
lookup-gc-wk (γ · pair 𝐖 𝐖₁) (there i) (wkext-wk p) = lookup-gc-wk γ i p
lookup-gc-wk (γ · inl 𝐖) (there i) (wkext-wk p) = lookup-gc-wk γ i p
lookup-gc-wk (γ · inr 𝐖) (there i) (wkext-wk p) = lookup-gc-wk γ i p
lookup-gc-wk (γ · lam M) (there i) (wkext-wk p) = lookup-gc-wk γ i p
lookup-gc-wk (γ · var i₂) (there i) (wkext-wk p) = lookup-gc-wk γ i p

lookup-gc-wk (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here wkext-id = wk-mval-id
lookup-gc-wk (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here (wkext-wk p) = wk-mval-id

lookup-gc-wk (γ ·﹝ M ╎ p ╎ K ﹞) (there i) {π = wk-cong π} wkext-id =
  let

    IH = lookup-gc-wk γ i {π = π} wkext-id

    c : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (wk-val (lookup-ctx-label-wk γ i M p K) (result (lookup-gc γ wkext-id i)))) (omval-to-mval (ψ-gc (lookup-gc γ wkext-id i)) (result (lookup-gc γ wkext-id i)))
    c = omval-wk (result (lookup-gc γ wkext-id i)) (lookup-gc-label-menvext γ i M p K)

    d : WkMVal (omval-to-mval (ψ-gc (lookup-gc (γ ·﹝ M ╎ p ╎ K ﹞) {π = wk-cong π} wkext-id (there i))) (result (lookup-gc (γ ·﹝ M ╎ p ╎ K ﹞) {π = wk-cong π} wkext-id (there i))))
               (omval-to-mval (ψ-gc (lookup-gc γ wkext-id i)) (result (lookup-gc γ wkext-id i)))
    d = subst (λ x → WkMVal x (omval-to-mval (ψ-gc (lookup-gc γ wkext-id i)) (result (lookup-gc γ wkext-id i)))) (lookup-omval-label-eq γ i M p K) c

    goal : WkMVal (omval-to-mval (ψ-gc (lookup-gc (γ ·﹝ M ╎ p ╎ K ﹞) {π = wk-cong π} wkext-id (there i))) (result (lookup-gc (γ ·﹝ M ╎ p ╎ K ﹞) {π = wk-cong π} wkext-id (there i))))
                  (M.lookup (there i) (gcmenv-to-menv γ wkext-id · jumpᵛ M (gcmenv-to-menv γ {π = π} wkext-id) (gcmcstack-to-mcstack γ p K)))
    goal = wk-mval-trans d IH
  in
  goal

lookup-gc-wk (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) (wkext-wk p) = lookup-gc-wk γ i p


eval-gc-wk : (γ : GCM.MEnv Γ) → (W : Γ ⊢ᵛ X) → {π : Γ ⊇ Δ} → (p : WkExt π)
          → WkMVal (omval-to-mval (ψ-gc (eval-gc γ p W)) (result (eval-gc γ p W))) (M.eval W (gcmenv-to-menv γ {π = wk-id} wkext-id))
eval-gc-wk γ (var i) p =
  let
    goal : WkMVal (omval-to-mval (ψ-gc (lookup-gc γ p i)) (result (lookup-gc γ p i))) (M.lookup i (gcmenv-to-menv γ wkext-id))
    goal = lookup-gc-wk γ i p
  in
  goal
eval-gc-wk {Γ = Γ} γ (lam M) p = wk-cloᵛ wk-id (sym (wk-comp-id-β M)) wk-menv-id
eval-gc-wk {Γ = Γ} {Δ = Δ} γ (pair V W) p =
  let
    mv = (eval-gc γ p V)
    mw = (eval-gc γ p W)
    m = squash-env (EvalGC.split mv) (EvalGC.split mw)

    IH₁ = eval-gc-wk γ V p
    goal₁ = wk-mval-trans (omval-wk (result mv) (MEnvExtSplit.m-part₂ (MEnvDiamondSplit.lhs-split m))) IH₁

    IH₂ = eval-gc-wk γ W p
    goal₂ = wk-mval-trans (omval-wk (result mw) (MEnvExtSplit.m-part₂ (MEnvDiamondSplit.rhs-split m))) IH₂
  in
  wk-pairᵛ goal₁ goal₂
eval-gc-wk γ unit p rewrite omval-unit (ψ-gc (eval-gc γ p unit)) (result (eval-gc γ p unit)) = wk-unitᵛ
eval-gc-wk γ (inl {Y = Y} V) p rewrite omval-inl {Y = Y} γ p V = wk-inlᵛ (eval-gc-wk γ V p)
eval-gc-wk γ (inr {X = X} V) p rewrite omval-inr {X = X} γ p V = wk-inrᵛ (eval-gc-wk γ V p)
eval-gc-wk γ (param t) p rewrite omval-param γ p t = wk-paramᵛ --rewrite omval-param γ p t | eval-p-comm γ t = wk-paramᵛ


gcexteq : {γ : GCM.MEnv Γ} {ψ : GCM.MEnv Ψ} → {π₁ : Γ ⊇ Ψ} → MEnvExt π₁ γ ψ → {π : Γ ⊇ Δ} → (p : WkExt π) → {π₂ : Ψ ⊇ Δ} → (p₂ : WkExt π₂)
          → gcmenv-to-menv γ p ≡ gcmenv-to-menv ψ p₂
gcexteq (menv-id γ) {π = π} wkext-id {π₂ = π₂} wkext-id = refl
gcexteq (menv-id γ) wkext-id {π₂ = wk-wk π₂} (wkext-wk p₂) = ql (wk-absurd wk-id π₂) _
gcexteq (menv-id γ) {π = wk-wk π₁} (wkext-wk p) wkext-id = ql (wk-absurd wk-id π₁) _
gcexteq (menv-id (γ · x)) (wkext-wk p) (wkext-wk p₂) = gcexteq (menv-id γ) p p₂
gcexteq (menv-id (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞)) (wkext-wk p) (wkext-wk p₂) = gcexteq (menv-id γ) p p₂
gcexteq {π₁ = wk-wk π₁} (menv-wk-omval mx 𝐖) wkext-id wkext-id = ql (wk-absurd wk-id π₁) _
gcexteq {π₁ = wk-wk π₁} (menv-wk-omval mx 𝐖) wkext-id {π₂ = wk-wk π₂} (wkext-wk p₂) = ql (wk-absurd wk-id (wk-trans π₁ (Wk.wk-wk π₂))) _
gcexteq (menv-wk-omval mx 𝐖) (wkext-wk p) wkext-id = gcexteq mx p WkExt.wkext-id
gcexteq (menv-wk-omval mx 𝐖) (wkext-wk p) (wkext-wk p₂) = gcexteq mx p (WkExt.wkext-wk p₂)
gcexteq {π₁ = wk-wk π₁} (menv-wk-jump mx M r K) wkext-id wkext-id = ql (wk-absurd (Wk.wk-wk π₁) π₁) _
gcexteq {π₁ = wk-wk π₁} (menv-wk-jump mx M r K) wkext-id {π₂ = wk-wk π₂} (wkext-wk p₂) = ql (wk-absurd (Wk.wk-wk π₁) π₂) _
gcexteq (menv-wk-jump mx M r K) (wkext-wk p) wkext-id = gcexteq mx p WkExt.wkext-id
gcexteq (menv-wk-jump mx M r K) (wkext-wk p) (wkext-wk p₂) = gcexteq mx p (WkExt.wkext-wk p₂)


gcstackeq : {γ : GCM.MEnv Γ} {ψ : GCM.MEnv Ψ} → {π₁ : Γ ⊇ Ψ} → MEnvExt π₁ γ ψ → {π : Γ ⊇ Δ} → (p : WkExt π) → {π₂ : Ψ ⊇ Δ} → (p₂ : WkExt π₂) → (K : GCM.CStack Δ X)
          → gcmcstack-to-mcstack γ p K ≡ gcmcstack-to-mcstack ψ p₂ K
gcstackeq (menv-id γ) wkext-id {π₂ = π₂} wkext-id K = refl

gcstackeq (menv-id γ) wkext-id {π₂ = wk-wk π₂} (wkext-wk p₂) K = ql (wk-absurd wk-id π₂) _
gcstackeq (menv-id γ) {π = wk-wk π₁} (wkext-wk p) wkext-id K = ql (wk-absurd wk-id π₁) _
gcstackeq (menv-id (γ · x)) (wkext-wk p) (wkext-wk p₂) ◻ = refl
gcstackeq (menv-id (γ · x)) (wkext-wk p) (wkext-wk p₂) (< x₁ ； x₂ >∷ K) rewrite gcexteq (menv-id γ) p p₂ = cong (< x₁ ； gcmenv-to-menv γ p₂ >∷_) (gcstackeq (menv-id (γ · x)) (wkext-trans (WkExt.wkext-wk p) x₂) (wkext-trans (WkExt.wkext-wk p₂) x₂) K)
gcstackeq (menv-id (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞)) (wkext-wk p) (wkext-wk p₂) ◻ = refl
gcstackeq (menv-id (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞)) (wkext-wk p) (wkext-wk p₂) (< x₃ ； x₄ >∷ K) rewrite gcexteq (menv-id γ) p p₂ = cong (< x₃ ； gcmenv-to-menv γ p₂ >∷_) (gcstackeq (menv-id (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞)) (wkext-trans (WkExt.wkext-wk p) x₄) (wkext-trans (WkExt.wkext-wk p₂) x₄) K)
gcstackeq {π₁ = wk-wk π₁} (menv-wk-omval mx 𝐖) wkext-id wkext-id K = ql (wk-absurd wk-id π₁) _
gcstackeq {π₁ = wk-wk π₁} (menv-wk-omval mx 𝐖) wkext-id {π₂ = wk-wk π₂} (wkext-wk p₂) K = ql (wk-absurd wk-id (wk-trans π₁ (Wk.wk-wk π₂))) _
gcstackeq (menv-wk-omval mx 𝐖) (wkext-wk p) wkext-id ◻ = refl
gcstackeq {ψ = ψ} (menv-wk-omval mx 𝐖) (wkext-wk p) {π₂ = π₂} wkext-id (< x ； x₁ >∷ K) rewrite gcexteq mx p {π₂ = π₂} wkext-id = cong (< x ； gcmenv-to-menv ψ WkExt.wkext-id >∷_) (gcstackeq (menv-wk-omval mx 𝐖) (wkext-trans (WkExt.wkext-wk p) x₁) x₁ K)
gcstackeq (menv-wk-omval mx 𝐖) (wkext-wk p) (wkext-wk p₂) ◻ = refl
gcstackeq {ψ = ψ} (menv-wk-omval mx 𝐖) (wkext-wk p) (wkext-wk p₂) (< x ； x₁ >∷ K) rewrite gcexteq mx p (wkext-wk p₂) = cong (< x ； gcmenv-to-menv ψ (WkExt.wkext-wk p₂) >∷_) (gcstackeq (menv-wk-omval mx 𝐖) (wkext-trans (WkExt.wkext-wk p) x₁) (wkext-trans (WkExt.wkext-wk p₂) x₁) K)
gcstackeq {π₁ = wk-wk π₁} (menv-wk-jump mx M r K₁) wkext-id wkext-id K = ql (wk-absurd (Wk.wk-wk π₁) π₁) _
gcstackeq {π₁ = wk-wk π₁} (menv-wk-jump mx M r K₁) wkext-id {π₂ = wk-wk π₂} (wkext-wk p₂) K = ql (wk-absurd (Wk.wk-wk π₁) π₂) _
gcstackeq (menv-wk-jump mx M r K₁) (wkext-wk p) wkext-id ◻ = refl
gcstackeq {ψ = ψ} (menv-wk-jump mx M r K₁) (wkext-wk p) {π₂ = π₂} wkext-id (< x ； x₁ >∷ K) rewrite gcexteq mx p {π₂ = π₂} wkext-id = cong (< x ； gcmenv-to-menv ψ WkExt.wkext-id >∷_) (gcstackeq (menv-wk-jump mx M r K₁) (wkext-trans (WkExt.wkext-wk p) x₁) x₁ K)
gcstackeq (menv-wk-jump mx M r K₁) (wkext-wk p) (wkext-wk p₂) ◻ = refl
gcstackeq {ψ = ψ} (menv-wk-jump mx M r K₁) (wkext-wk p) (wkext-wk p₂) (< x ； x₁ >∷ K) rewrite gcexteq mx p (wkext-wk p₂) = cong (< x ； gcmenv-to-menv ψ (WkExt.wkext-wk p₂) >∷_) (gcstackeq (menv-wk-jump mx M r K₁) (wkext-trans (WkExt.wkext-wk p) x₁) (wkext-trans (WkExt.wkext-wk p₂) x₁) K)


wk-menv-id-t : {Γ Δ : Ctx} → (γ : GCM.MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → (W : Γ ⊢ᵛ X) → WkMEnv wk-id (gcmenv-to-menv (ψ-gc (eval-gc γ p W)) (MEnvExtSplit.p-part₁ (EvalGC.split (eval-gc γ p W)))) (gcmenv-to-menv γ p)
wk-menv-id-t γ p W =
  let
    a = eval-gc γ p W
    b = gcmenv-to-menv γ p
    c = gcexteq (menvext a) p (MEnvExtSplit.p-part₁ (EvalGC.split a))
  in
  subst (λ x → WkMEnv wk-id x b) c wk-menv-id

wk-cstack : {Γ Δ : Ctx} → (γ : GCM.MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → (W : Γ ⊢ᵛ X) → (K : GCM.CStack Δ X) →
            WkCStack (gcmcstack-to-mcstack (ψ-gc (eval-gc γ p W)) (MEnvExtSplit.p-part₁ (EvalGC.split (eval-gc γ p W))) K) (gcmcstack-to-mcstack γ p K)
wk-cstack γ p W ◻ = wk-cstack-empty
wk-cstack γ p W (< M ； p₁ >∷ K) =
  let
    a = eval-gc γ p W

    b : WkCStack (gcmcstack-to-mcstack (ψ-gc (eval-gc γ p W)) (wkext-trans (MEnvExtSplit.p-part₁ (EvalGC.split (eval-gc γ p W))) p₁) K) (gcmcstack-to-mcstack γ (wkext-trans p p₁) K)
    b = subst (λ x → WkCStack x (gcmcstack-to-mcstack γ (wkext-trans p p₁) K)) (gcstackeq (menvext a) (wkext-trans p p₁) _ K) (wk-cstack-id {K = (gcmcstack-to-mcstack γ (wkext-trans p p₁) K)})

    goal : WkCStack (< M ； gcmenv-to-menv (ψ-gc (eval-gc γ p W)) (MEnvExtSplit.p-part₁ (EvalGC.split (eval-gc γ p W))) >∷ gcmcstack-to-mcstack (ψ-gc (eval-gc γ p W)) (wkext-trans (MEnvExtSplit.p-part₁ (EvalGC.split (eval-gc γ p W))) p₁) K) (< M ； gcmenv-to-menv γ p >∷ gcmcstack-to-mcstack γ (wkext-trans p p₁) K)
    goal = wk-cstack-push {M₂ = M} wk-id (sym (wk-comp-id-β M)) (wk-menv-id-t γ p W) b
  in
  goal


--------------------------------------------------------------------------
---- lemmas for return→ case

wkmenv-id-eq : (γ : GCM.MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → WkMEnv π (gcmenv-to-menv γ wkext-id) (gcmenv-to-menv γ p)
wkmenv-id-eq {Γ = Γ} {Δ = Γ} γ {π = π} wkext-id = wk-menv-id {γ = gcmenv-to-menv γ {π = π} wkext-id}
wkmenv-id-eq (γ · 𝐖) {π = wk-wk π} (wkext-wk p) =
  let
    IH = wkmenv-id-eq γ p

    goal : WkMEnv (wk-wk π) (gcmenv-to-menv (γ · 𝐖) {π = wk-id} wkext-id) (gcmenv-to-menv γ p)
    goal = wk-menv-wk (omval-to-mval γ 𝐖) (wkmenv-id-eq γ p)
  in
  goal
wkmenv-id-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) {π = wk-wk π} (wkext-wk p) =
  let
    IH = wkmenv-id-eq γ p

    goal : WkMEnv (Wk.wk-wk π) (gcmenv-to-menv (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) {π = wk-id} wkext-id) (gcmenv-to-menv γ p)
    goal = wk-menv-wk (jumpᵛ x (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ x₁ x₂)) (wkmenv-id-eq γ p)
  in
  goal


gcmcstack-wk-eq₁ : (γ : GCM.MEnv Γ) → (𝐖 : Val Γ Y) → {π : Γ ⊇ Δ} → (p : WkExt π) → (K : GCM.CStack Δ X)
                  → gcmcstack-to-mcstack γ p K ≡ gcmcstack-to-mcstack (γ · 𝐖) (wkext-wk p) K
gcmcstack-wk-eq₁ γ 𝐖 p ◻ = refl
gcmcstack-wk-eq₁ γ 𝐖 {π = π} p (< N ； wkext-id >∷ K) = cong (< N ； gcmenv-to-menv γ p >∷_) (gcmcstack-wk-eq₁ γ 𝐖 (wkext-trans p {ρ = wk-id} wkext-id) K)
gcmcstack-wk-eq₁ γ 𝐖 p (< N ； wkext-wk p₁ >∷ K) = cong (< N ； gcmenv-to-menv γ p >∷_) (gcmcstack-wk-eq₁ γ 𝐖 (wkext-trans p (wkext-wk p₁)) K)

--------------------------------------------------------------------------
---- lemma for inc→ case
gcmcstack-wk-eq : (γ : GCM.MEnv Γ) → (N : (Γ ∙ `𝓅) ⊢ᶜ X) → {π : Γ ⊇ Δ} → (p : WkExt π) → (K : GCM.CStack Δ X)
                  → {π₁ : Γ ⊇ Ψ} → (p₁ : WkExt π₁) → (K₁ : GCM.CStack Ψ X₁)
                  → gcmcstack-to-mcstack γ p₁ K₁ ≡ gcmcstack-to-mcstack (γ ·﹝ N ╎ p ╎ K ﹞) (wkext-wk p₁) K₁
gcmcstack-wk-eq γ N p K p₁ ◻ = refl
gcmcstack-wk-eq γ N p K p₁ (< N₂ ； wkext-id >∷ K₁) = cong (< N₂ ； gcmenv-to-menv γ p₁ >∷_) (gcmcstack-wk-eq γ N p K p₁ K₁)
gcmcstack-wk-eq γ N p K p₁ (< N₂ ； wkext-wk p₂ >∷ K₁) = cong (< N₂ ； gcmenv-to-menv γ p₁ >∷_) (gcmcstack-wk-eq γ N p K (wkext-trans p₁ (wkext-wk p₂)) K₁)

--------------------------------------------------------------------------
---- lemmas for rec→ case

{-
omval-str-param-eq₀ : (γ : GCM.MEnv Γ) → (𝐕 : OMVal Γ X) → (i : (Γ ∙ X) ∋ `𝓅) → omval-to-mval γ (str-param (var i) (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕)) ≡ omval-to-mval (γ · 𝐕) (var i)
omval-str-param-eq₀ ⋄ (param c) here = refl
omval-str-param-eq₀ (γ · 𝐖) 𝐕 here =
  let
    goal : omval-to-mval (γ · 𝐖) (str-param 𝐕 (WkExt.wkext-id) (γ · 𝐖)) ≡ omval-to-mval (γ · 𝐖) 𝐕
    goal = subst (λ x → omval-to-mval (γ · 𝐖) x ≡ omval-to-mval (γ · 𝐖) 𝐕) (sym (str-param-id (γ · 𝐖) 𝐕)) refl
  in
  goal
omval-str-param-eq₀ (γ · 𝐖) 𝐕 (there i) = subst (λ x → omval-to-mval (γ · 𝐖) x ≡ omval-to-mval (γ · 𝐖) (var i)) (sym (str-param-id (γ · 𝐖) (var i))) refl
omval-str-param-eq₀ (γ ·﹝ M ╎ p ╎ K ﹞) 𝐕 here = subst (λ x → omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) x ≡ omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) 𝐕) (sym (str-param-id (γ ·﹝ M ╎ p ╎ K ﹞) 𝐕)) refl
omval-str-param-eq₀ (γ ·﹝ M ╎ p ╎ K ﹞) 𝐕 (there i) = subst (λ x → omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) x ≡ omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (var i)) (sym (str-param-id (γ ·﹝ M ╎ p ╎ K ﹞) (var i))) refl

omval-str-param-eq : (γ : GCM.MEnv Γ) → (𝐕 : OMVal Γ X) → (𝐖 : OMVal (Γ ∙ X) `𝓅) → omval-to-mval γ (str-param 𝐖 (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕)) ≡ omval-to-mval (γ · 𝐕) 𝐖
omval-str-param-eq γ 𝐕 (var i) = omval-str-param-eq₀ γ 𝐕 i
omval-str-param-eq γ 𝐕 (param c) = refl

lookup-omval-comm : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → (M.lookup i (gcmenv-to-menv γ wkext-id)) ≡ (omval-to-mval γ (var i))
lookup-omval-comm ⋄ ()
lookup-omval-comm (γ · x) here = refl
lookup-omval-comm (γ · x) (there i) = lookup-omval-comm γ i
lookup-omval-comm (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here = refl
lookup-omval-comm (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) = lookup-omval-comm γ i


lookup-label-v : (i : Γ ∋ `ℓ) → (𝐖 : OMVal Γ `𝓅) → (γ : GCM.MEnv Γ) → (jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval γ 𝐖)) ≡ (gcmcstate-to-mcstate (lookup-label i 𝐖 γ))
lookup-label-v here 𝐖 (γ · var i) =
  let
    IH = lookup-label-v i (str-param 𝐖 (WkExt.wkext-wk WkExt.wkext-id) (γ · var i)) γ

    a : (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) ≡ (omval-to-mval γ (var i))
    a  = lookup-omval-comm γ i

    b : omval-to-mval (γ · var i) 𝐖 ≡ omval-to-mval γ (str-param 𝐖 (WkExt.wkext-wk WkExt.wkext-id) (γ · var i))
    b = sym (omval-str-param-eq γ (var i) 𝐖)

    d : jump-to-state (omval-to-mval γ (var i)) (omval-to-mval (γ · var i) 𝐖) ≡ jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval γ (str-param 𝐖 (WkExt.wkext-wk WkExt.wkext-id) (γ · var i)))
    d = subst₂ (λ x y → jump-to-state (omval-to-mval γ (var i)) (omval-to-mval (γ · var i) 𝐖) ≡ jump-to-state x y) (sym a) b refl

    goal : jump-to-state (omval-to-mval γ (var i)) (omval-to-mval (γ · var i) 𝐖) ≡ gcmcstate-to-mcstate (lookup-label i (str-param 𝐖 (WkExt.wkext-wk WkExt.wkext-id) (γ · var i)) γ)
    goal = trans d IH
  in
  goal
lookup-label-v here (var (there i)) (γ ·﹝ M ╎ p ╎ K ﹞) =
  let
    b :      ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i) ╎ gcmcstack-to-mcstack γ p K ⟩
           ≡ ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i) ╎ gcmcstack-to-mcstack (γ · (var i)) (WkExt.wkext-wk p) K ⟩
    b = subst (λ x → ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i) ╎ gcmcstack-to-mcstack γ p K ⟩ ≡ ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i) ╎ x ⟩) (sym (gcstackeq (menv-wk-omval (menv-id γ) (var i)) (WkExt.wkext-wk p) p K)) refl

    goal :   ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i) ╎ gcmcstack-to-mcstack γ p K ⟩
           ≡ ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (str-param (var i) WkExt.wkext-id γ) ╎ gcmcstack-to-mcstack (γ · str-param (var i) WkExt.wkext-id γ) (WkExt.wkext-wk p) K ⟩
    goal = subst (λ x → ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i) ╎ gcmcstack-to-mcstack γ p K ⟩ ≡ ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ x ╎ gcmcstack-to-mcstack (γ · x) (WkExt.wkext-wk p) K ⟩) (sym (str-param-id γ (var i))) b
  in
  goal
lookup-label-v here (param c) (γ ·﹝ M ╎ p ╎ K ﹞) =
  let
    goal :   ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · (paramᵛ c) ╎ gcmcstack-to-mcstack γ p K ⟩
           ≡ ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · (paramᵛ c) ╎ gcmcstack-to-mcstack (γ · (param c)) (WkExt.wkext-wk p) K ⟩
    goal = subst (λ x → ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · (paramᵛ c) ╎ gcmcstack-to-mcstack γ p K ⟩ ≡ ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · (paramᵛ c) ╎ x ⟩) (sym (gcstackeq (menv-wk-omval (menv-id γ) (param c)) (WkExt.wkext-wk p) p K)) refl
  in
  goal
lookup-label-v (there i) (var i₂) (γ · 𝐕) =
  let
    IH :   jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval γ (str-param (var i₂) (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕))) ≡ gcmcstate-to-mcstate (lookup-label i (str-param (var i₂) (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕)) γ)
    IH = lookup-label-v i (str-param (var i₂) (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕)) γ
    goal : jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval (γ · 𝐕) (var i₂)) ≡ gcmcstate-to-mcstate (lookup-label i (str-param (var i₂) (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕)) γ)
    goal = subst (λ x → jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) x ≡ gcmcstate-to-mcstate (lookup-label i (str-param (var i₂) (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕)) γ))
                 (omval-str-param-eq₀ γ 𝐕 i₂) IH
  in
  goal
lookup-label-v (there i) (param c) (γ · 𝐕) = lookup-label-v i (str-param (param c) (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕)) γ
lookup-label-v (there i) (var (there i₁)) (γ ·﹝ M ╎ p ╎ K ﹞) =
  let
    IH = lookup-label-v i (str-param (var (there i₁)) (WkExt.wkext-wk WkExt.wkext-id) (γ · (var i))) γ
    goal :  jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval γ (var i₁)) ≡ gcmcstate-to-mcstate (lookup-label i (str-param (var i₁) WkExt.wkext-id γ) γ)
    goal = subst (λ x → jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval γ x) ≡ gcmcstate-to-mcstate (lookup-label i (str-param (var i₁) WkExt.wkext-id γ) γ))  ((str-param-id γ (var i₁))) IH
  in
  goal
lookup-label-v (there i) (param c) (γ ·﹝ M ╎ p ╎ K ﹞) =
  lookup-label-v i (str-param (param c) (WkExt.wkext-wk WkExt.wkext-id) (γ · (var i))) γ

omval-lookup-ext-eq : (γ : GCM.MEnv Γ) → (δ : GCM.MEnv Δ) → {π : Γ ⊇ Δ} → (MEnvExt π γ δ) → (𝐖 : GCM.OMVal Δ `𝓅) → omval-to-mval γ (wk-omval π 𝐖) ≡ omval-to-mval δ 𝐖
omval-lookup-ext-eq ⋄ ⋄ (menv-id γ) (param c) = refl
omval-lookup-ext-eq ⋄ (δ · x) () 𝐖
omval-lookup-ext-eq ⋄ (δ ·﹝ x ╎ x₁ ╎ x₂ ﹞) () 𝐖
omval-lookup-ext-eq (γ · x) ⋄ (menv-wk-omval mx 𝐖) (param c) = refl
omval-lookup-ext-eq (γ · x) (δ · _) (menv-id γ₁) (var i) = refl
omval-lookup-ext-eq (γ · x) (δ · _) (menv-id γ₁) (param c) = refl
omval-lookup-ext-eq (γ · x) (δ · x₁) {π = wk-wk π} (menv-wk-omval mx 𝐖) (var i) = omval-lookup-ext-eq γ (δ · x₁) {π = π} mx (var i)
omval-lookup-ext-eq (γ · x) (δ · x₁) (menv-wk-omval mx 𝐖) (param c) = refl
omval-lookup-ext-eq (γ · x) (δ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞) {π = wk-wk π} (menv-wk-omval mx 𝐖) (var i) = omval-lookup-ext-eq γ (δ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞) {π = π} mx (var i)
omval-lookup-ext-eq (γ · x) (δ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞) (menv-wk-omval mx 𝐖) (param c) = refl
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) ⋄ (menv-wk-jump mx M r K) (param c) = refl
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ · x₃) {π = wk-wk π} (menv-wk-jump mx M r K) (var i) = omval-lookup-ext-eq γ (δ · x₃) {π = π} mx (var i)
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ · x₃) (menv-wk-jump mx M r K) (param c) = refl
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ ·﹝ _ ╎ _ ╎ _ ﹞) (menv-id γ₁) (var i) = refl
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ ·﹝ _ ╎ _ ╎ _ ﹞) (menv-id γ₁) (param c) = refl
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ ·﹝ x₃ ╎ x₄ ╎ x₅ ﹞) {π = wk-wk π} (menv-wk-jump mx M r K) (var i) = omval-lookup-ext-eq γ (δ ·﹝ x₃ ╎ x₄ ╎ x₅ ﹞) {π = π} mx (var i)
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ ·﹝ x₃ ╎ x₄ ╎ x₅ ﹞) (menv-wk-jump mx M r K) (param c) = refl


lookup-t-eq : (i : Γ ∋ `𝓅) → (γ : GCM.MEnv Γ) → omval-to-mval γ (GCM.lookup i γ) ≡ M.lookup i (gcmenv-to-menv γ wkext-id)
lookup-t-eq here (γ · var i) = refl
lookup-t-eq here (γ · param c) = refl
lookup-t-eq (there i) (γ · 𝐖) =
  let
    IH = lookup-t-eq i γ
    goal : omval-to-mval (γ · 𝐖) (wk-omval (Wk.wk-wk wk-id) (GCM.lookup i γ)) ≡ M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)
    goal = trans (omval-lookup-ext-eq (γ · 𝐖) γ (menv-wk-omval (menv-id γ) 𝐖) (GCM.lookup i γ)) IH
  in
  goal
lookup-t-eq (there i) (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) =
  let
    IH = lookup-t-eq i γ
    goal = trans (omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) γ (menv-wk-jump (menv-id γ) x x₁ x₂) (GCM.lookup i γ)) IH
  in
  goal


omval-eval-eq : (W : Γ ⊢ᵛ `𝓅) → (γ : GCM.MEnv Γ) → omval-to-mval γ (GCM.eval γ W) ≡ (M.eval W (gcmenv-to-menv γ WkExt.wkext-id))
omval-eval-eq (Syntax.var i) γ =
  let
    goal : omval-to-mval γ (GCM.lookup i γ) ≡ M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)
    goal = lookup-t-eq i γ
  in
  goal
omval-eval-eq (Syntax.param t) γ rewrite eval-p-comm γ t = refl


lookup-label-wk : (i : Γ ∋ `ℓ) → (W : Γ ⊢ᵛ `𝓅) → (γ : GCM.MEnv Γ) → MProps.WkCState (jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id))) (gcmcstate-to-mcstate (lookup-label i (GCM.eval γ W) γ))

lookup-label-wk i W γ rewrite sym (lookup-label-v i (GCM.eval γ W) γ) | omval-eval-eq W γ = wk-cstate-id

eval-jump-wk : (V : Γ ⊢ᵛ `ℓ) → (W : Γ ⊢ᵛ `𝓅) → (γ : GCM.MEnv Γ) → MProps.WkCState (jump-to-state (M.eval V (gcmenv-to-menv γ WkExt.wkext-id)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id))) (gcmcstate-to-mcstate (GCM.eval-jump V W γ))
eval-jump-wk (var i) W γ = lookup-label-wk i W γ
-}

{-
lookup-label-v : (i : Γ ∋ `ℓ) → (𝐖 : Val Γ `𝓅) → (γ : GCM.MEnv Γ) → (jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval γ 𝐖)) ≡ (gcmcstate-to-mcstate (lookup-label i (eval-p γ 𝐖) γ))
lookup-label-v i V γ = {!!}

omval-eval-eq : (W : Γ ⊢ᵛ `𝓅) → (γ : GCM.MEnv Γ) → omval-to-mval γ (GCM.eval γ W) ≡ (M.eval W (gcmenv-to-menv γ WkExt.wkext-id))
omval-eval-eq (Syntax.var i) γ =
  let
    goal : omval-to-mval γ (GCM.lookup i γ) ≡ M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)
    goal = {!!} --lookup-t-eq i γ
  in
  goal
omval-eval-eq (Syntax.param t) γ = omval-param γ WkExt.wkext-id t
-}

mutual
  close-v-ext-eq : (γ : GCM.MEnv Γ) → (δ : GCM.MEnv Δ) → {π : Γ ⊇ Δ} → (MEnvExt π γ δ) → {n : ℕ} → (v : Vec (Param Δ) n) → (close-vec γ (wk-ps π v)) ≡ (close-vec δ v)
  close-v-ext-eq γ δ mx [] = refl
  close-v-ext-eq γ δ mx (t ∷ v) = cong₂ _∷_ (close-ext-eq γ δ mx t) (close-v-ext-eq γ δ mx v)

  close-ext-eq : (γ : GCM.MEnv Γ) → (δ : GCM.MEnv Δ) → {π : Γ ⊇ Δ} → (MEnvExt π γ δ) → (c : Param Δ) → (close-param γ (wk-p π c)) ≡ (close-param δ c)
  close-ext-eq γ γ (menv-id γ) (pvar (there i)) = refl
  close-ext-eq (γ · 𝐖) δ (menv-wk-omval mx 𝐖) (pvar (there i)) = close-ext-eq γ δ mx (Param.pvar (there i))
  close-ext-eq (γ ·﹝ M ╎ r ╎ K ﹞) δ (menv-wk-jump mx M r K) (pvar (there i)) = close-ext-eq γ δ mx (Param.pvar (there i))
  close-ext-eq γ γ {π = π} (menv-id γ) (pop o x) = refl
  close-ext-eq (γ · 𝐖) δ {π = wk-wk π} (menv-wk-omval mx 𝐖) (pop o x) =
    let
      goal : Param.pop o (close-vec (γ · 𝐖) (wk-ps (Wk.wk-wk π) x)) ≡ close-param δ (Param.pop o x)
      goal = trans (cong (pop o) (close-v-ext-eq (γ · 𝐖) δ (menv-wk-omval mx 𝐖) x)) (param-close-comm δ o {n = Theory.ar 𝕋 o} x)
    in
    goal
  close-ext-eq γ δ {π = π} (menv-wk-jump mx M r K) (pop o x) = trans (cong (pop o) (close-v-ext-eq γ δ (menv-wk-jump mx M r K) x)) (param-close-comm δ o {n = Theory.ar 𝕋 o} x)
  close-ext-eq (γ · x) (γ · x) (menv-id (γ · x)) (pvar here) = refl
  close-ext-eq (γ · x) (δ · Syntax.var i) {π = wk-wk π} (menv-wk-omval mx 𝐖) (pvar here) =
    let
      goal : close-param γ (Param.pvar (wk-mem π here)) ≡ close-param δ (Param.pvar i)
      goal = close-ext-eq γ (δ · (var i)) mx (Param.pvar here)
    in
    goal
  close-ext-eq (γ · x) (δ · Syntax.param t) {π = wk-wk π} (menv-wk-omval mx 𝐖) (pvar here) = close-ext-eq γ (δ · (param t)) mx (Param.pvar here)
  close-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ · x₃) (menv-wk-jump mx M r K) (pvar here) = close-ext-eq γ (δ · x₃) mx (Param.pvar here)


omval-lookup-ext-eq : (γ : GCM.MEnv Γ) → (δ : GCM.MEnv Δ) → {π : Γ ⊇ Δ} → (MEnvExt π γ δ) → (𝐖 : Val Δ `𝓅) → omval-to-mval γ (wk-val π 𝐖) ≡ omval-to-mval δ 𝐖
omval-lookup-ext-eq ⋄ ⋄ (menv-id γ) (param c) = refl
omval-lookup-ext-eq ⋄ (δ · x) () 𝐖
omval-lookup-ext-eq ⋄ (δ ·﹝ x ╎ x₁ ╎ x₂ ﹞) () 𝐖
omval-lookup-ext-eq (γ · x) ⋄ (menv-wk-omval mx 𝐖) (param c) = cong paramᵛ (close-ext-eq (γ · x) ⋄ (menv-wk-omval mx x) c)
omval-lookup-ext-eq (γ · x) (δ · _) (menv-id γ₁) (var i) = refl
omval-lookup-ext-eq (γ · x) (δ · _) (menv-id γ₁) (param c) = refl
omval-lookup-ext-eq (γ · x) (δ · x₁) {π = wk-wk π} (menv-wk-omval mx 𝐖) (var i) = omval-lookup-ext-eq γ (δ · x₁) {π = π} mx (var i)
omval-lookup-ext-eq (γ · x) (δ · x₁) (menv-wk-omval mx 𝐖) (param c) = cong paramᵛ (close-ext-eq (γ · x) (δ · x₁) (menv-wk-omval mx 𝐖) c    )
omval-lookup-ext-eq (γ · x) (δ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞) {π = wk-wk π} (menv-wk-omval mx 𝐖) (var i) = omval-lookup-ext-eq γ (δ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞) {π = π} mx (var i)
omval-lookup-ext-eq (γ · x) (δ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞) (menv-wk-omval mx 𝐖) (param c) = cong paramᵛ (close-ext-eq (γ · x) (δ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞) (menv-wk-omval mx 𝐖) c)
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) ⋄ (menv-wk-jump mx M r K) (param c) = cong paramᵛ (close-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) ⋄ (menv-wk-jump mx M r K) c)
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ · x₃) {π = wk-wk π} (menv-wk-jump mx M r K) (var i) = omval-lookup-ext-eq γ (δ · x₃) {π = π} mx (var i)
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ · x₃) (menv-wk-jump mx M r K) (param c) = cong paramᵛ (close-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ · x₃) (menv-wk-jump mx M r K) c)
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ ·﹝ _ ╎ _ ╎ _ ﹞) (menv-id γ₁) (var i) = refl
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ ·﹝ _ ╎ _ ╎ _ ﹞) (menv-id γ₁) (param c) = refl
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ ·﹝ x₃ ╎ x₄ ╎ x₅ ﹞) {π = wk-wk π} (menv-wk-jump mx M r K) (var i) = omval-lookup-ext-eq γ (δ ·﹝ x₃ ╎ x₄ ╎ x₅ ﹞) {π = π} mx (var i)
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ ·﹝ x₃ ╎ x₄ ╎ x₅ ﹞) (menv-wk-jump mx M r K) (param c) = cong paramᵛ (close-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ ·﹝ x₃ ╎ x₄ ╎ x₅ ﹞) (menv-wk-jump mx M r K) c)

omval-lookup-l-ext-eq : (γ : GCM.MEnv Γ) → (δ : GCM.MEnv Δ) → {π : Γ ⊇ Δ} → (MEnvExt π γ δ) → (𝐖 : Val Δ `ℓ) → omval-to-mval γ (wk-val π 𝐖) ≡ omval-to-mval δ 𝐖
omval-lookup-l-ext-eq ⋄ (δ · x) () (Syntax.var here)
omval-lookup-l-ext-eq (γ · x) (δ · x) (menv-id γ₁) (Syntax.var here) = refl
omval-lookup-l-ext-eq (γ · x₁) (δ · x) (menv-wk-omval p 𝐖) (Syntax.var (there i)) = omval-lookup-l-ext-eq γ (δ · x) p (var (_∋_.there i))
omval-lookup-l-ext-eq (γ · x₁) (δ · Syntax.var i) (menv-wk-omval p 𝐖) (Syntax.var here) = omval-lookup-l-ext-eq γ (δ · var i) p (var _∋_.here)
omval-lookup-l-ext-eq (γ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞) (δ · x) (menv-wk-jump p M r K) (Syntax.var here) = omval-lookup-l-ext-eq γ (δ · x) p (var here)
omval-lookup-l-ext-eq ⋄ (δ · x) () (Syntax.var (there i))
omval-lookup-l-ext-eq (γ · x) (δ · x) (menv-id γ₁) (Syntax.var (there i)) = refl
omval-lookup-l-ext-eq (γ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞) (δ · x) (menv-wk-jump p M r K) (Syntax.var (there i)) = omval-lookup-l-ext-eq γ (δ · x) p (var (_∋_.there i))
omval-lookup-l-ext-eq ⋄ (δ ·﹝ x ╎ x₁ ╎ x₂ ﹞) () (Syntax.var i)
omval-lookup-l-ext-eq (γ · x₃) (δ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (menv-wk-omval p 𝐖) (Syntax.var i) = omval-lookup-l-ext-eq γ (δ ·﹝ x ╎ x₁ ╎ x₂ ﹞) p (var i)
omval-lookup-l-ext-eq (γ ·﹝ x ╎ x₃ ╎ x₄ ﹞) (δ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (menv-id γ₁) (Syntax.var i) = refl
omval-lookup-l-ext-eq (γ ·﹝ x₃ ╎ x₄ ╎ x₅ ﹞) (δ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (menv-wk-jump p M r K) (Syntax.var i) = omval-lookup-l-ext-eq γ (δ ·﹝ x ╎ x₁ ╎ x₂ ﹞) p (var i)

lookup-t-eq : (i : Γ ∋ `𝓅) → (γ : GCM.MEnv Γ) → omval-to-mval γ (GCM.lookup i γ) ≡ M.lookup i (gcmenv-to-menv γ wkext-id)
lookup-t-eq here (γ · var i) = refl
lookup-t-eq here (γ · param c) =
  let
    goal : paramᵛ (close-param (γ · param c) (wk-p (Wk.wk-wk wk-id) c)) ≡ paramᵛ (close-param γ c)
    goal = cong paramᵛ (close-ext-eq (γ · param c) γ (menv-wk-omval (menv-id γ) (param c)) c)
  in
  goal
lookup-t-eq (there i) (γ · 𝐖) =
  let
    IH = lookup-t-eq i γ
    goal : omval-to-mval (γ · 𝐖) (wk-val (Wk.wk-wk wk-id) (GCM.lookup i γ)) ≡ M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)
    goal = trans (omval-lookup-ext-eq (γ · 𝐖) γ (menv-wk-omval (menv-id γ) 𝐖) (GCM.lookup i γ)) IH
  in
  goal
lookup-t-eq (there i) (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) =
  let
    IH = lookup-t-eq i γ
    goal = trans (omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) γ (menv-wk-jump (menv-id γ) x x₁ x₂) (GCM.lookup i γ)) IH
  in
  goal

close-param-idem : (γ : GCM.MEnv Γ) → (t : Param Γ) → close-param ⋄ (close-param γ t) ≡ (close-param γ t)
close-param-idem ⋄ (pop o x) = refl
close-param-idem (γ · x) (pvar (there i)) = close-param-idem γ (pvar i)
close-param-idem (γ · x) (pop o x₁) = refl
close-param-idem (γ · Syntax.var i) (pvar here) = close-param-idem γ (pvar i)
close-param-idem (γ · Syntax.param t) (pvar here) = close-param-idem γ t
close-param-idem (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (pvar (there i)) = close-param-idem γ (pvar i)
close-param-idem (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (pop o x₃) = refl

mutual
  close-close-vec : (γ : GCM.MEnv Γ) → {n : ℕ} → (v : Vec (Param ε) n) → v ≡ close-vec γ (wk-ps wk-emp v)
  close-close-vec γ [] = refl
  close-close-vec γ (x ∷ v) = cong₂ _∷_ (close-close-param γ x) (close-close-vec γ v)

  close-close-param : (γ : GCM.MEnv Γ) → (t : Param ε) → t ≡ close-param γ (wk-p wk-emp t)
  close-close-param ⋄ (pop o x) = refl
  close-close-param (γ · x₁) (pop o x) =  cong (pop o) (close-close-vec (γ · x₁) x)
  close-close-param (γ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞) (pop o x) = cong (pop o) (close-close-vec (γ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞) x)

omval-gcm-lookup-eq : (γ : GCM.MEnv Γ) → (i : Γ ∋ `ℓ) → (omval-to-mval γ (var i)) ≡ omval-to-mval γ (GCM.lookup i γ)
omval-gcm-lookup-eq ⋄ ()
omval-gcm-lookup-eq (γ · W) here = sym (omval-lookup-l-ext-eq (γ · W) γ (menv-wk-omval (menv-id γ) W) W)
omval-gcm-lookup-eq (γ · W) (there i) =
  let
    IH = omval-gcm-lookup-eq γ i
    goal : omval-to-mval γ (var i) ≡ omval-to-mval (γ · W) (wk-val (Wk.wk-wk wk-id) (GCM.lookup i γ))
    goal = trans IH (sym (omval-lookup-l-ext-eq (γ · W) γ (menv-wk-omval (menv-id γ) W) (GCM.lookup i γ)))
  in
  goal
omval-gcm-lookup-eq (γ ·﹝ M ╎ p ╎ K ﹞) here = refl
omval-gcm-lookup-eq (γ ·﹝ M ╎ p ╎ K ﹞) (there i) =
  let
    IH = omval-gcm-lookup-eq γ i
    goal = trans IH (sym (omval-lookup-l-ext-eq (γ ·﹝ M ╎ p ╎ K ﹞) γ (menv-wk-jump (menv-id γ) M p K) (GCM.lookup i γ)))
  in
  goal


omval-gcm-lookup-p-eq : (γ : GCM.MEnv Γ) → (i : Γ ∋ `𝓅) → (omval-to-mval γ (var i)) ≡ omval-to-mval γ (GCM.lookup i γ)
omval-gcm-lookup-p-eq ⋄ ()
omval-gcm-lookup-p-eq (γ · W) (there i) = trans (omval-gcm-lookup-p-eq γ i) (sym (omval-lookup-ext-eq (γ · W) γ (menv-wk-omval (menv-id γ) W) (GCM.lookup i γ)))
omval-gcm-lookup-p-eq (γ ·﹝ M ╎ p ╎ K ﹞) (there i) = trans (omval-gcm-lookup-p-eq γ i) (sym (omval-lookup-ext-eq (γ ·﹝ M ╎ p ╎ K ﹞) γ (menv-wk-jump (menv-id γ) M p K) (GCM.lookup i γ)))
omval-gcm-lookup-p-eq (γ · Syntax.var i) here = refl
omval-gcm-lookup-p-eq (γ · Syntax.param t) here = cong paramᵛ (sym (param-wk-drop₁ (param t) t wk-id γ))

eval-p-omval-eq : (γ : GCM.MEnv Γ) → (W : Γ ⊢ᵛ `𝓅) → omval-to-mval ⋄ (eval-p γ W) ≡ M.eval W (gcmenv-to-menv γ wkext-id)
eval-p-omval-eq ⋄ (Syntax.param t) = cong paramᵛ (trans (close-param-idem ⋄ t) (param-mval-eq ⋄ t))
eval-p-omval-eq (γ · x) (Syntax.var (there i)) = eval-p-omval-eq γ (var i)
eval-p-omval-eq (γ · x) (Syntax.param t) = cong paramᵛ (trans (close-param-idem (γ · x) t) (param-mval-eq (γ · x) t))
eval-p-omval-eq (γ · Syntax.var i) (Syntax.var here) =
  let
    IH = eval-p-omval-eq γ (var i)
    a : omval-to-mval γ (GCM.lookup i γ) ≡ M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)
    a = omval-p-val-lookup γ i
    b : omval-to-mval γ (var i) ≡ M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)
    b = trans (omval-gcm-lookup-p-eq γ i) a
  in
  trans IH (sym (trans (omval-gcm-lookup-p-eq γ i) a))
eval-p-omval-eq (γ · Syntax.param t) (Syntax.var here) = cong paramᵛ (close-param-idem γ t)
eval-p-omval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (Syntax.var (there i)) = eval-p-omval-eq γ (var i)
eval-p-omval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (Syntax.param t) = cong paramᵛ (trans (close-param-idem (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) t) (param-mval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) t))

mutual
  sub-v-empty-eq : {n : ℕ} → (v : Vec (Param ε) n) → (γ : M.MEnv Γ) → sub-ps unparam (menv-sub ⋄) v ≡ sub-ps unparam (menv-sub γ) (wk-ps wk-emp v)
  sub-v-empty-eq [] γ = refl
  sub-v-empty-eq (t ∷ v) γ = cong₂ _∷_ (sub-empty-eq t γ) (sub-v-empty-eq v γ)

  sub-empty-eq : (t : Param ε) → (γ : M.MEnv Γ) → sub-p unparam (menv-sub ⋄) t ≡ sub-p unparam (menv-sub γ) (wk-p wk-emp t)
  sub-empty-eq t ⋄ = refl
  sub-empty-eq (pop o v) (γ · V) = cong (pop o) (sub-v-empty-eq v (γ · V))

eval-omval-emp-eq : (γ : M.MEnv Γ) → (V : ε ⊢ᵛ `𝓅) → M.eval (wk-val wk-emp V) γ ≡ omval-to-mval ⋄ V
eval-omval-emp-eq γ (param t) =
  cong paramᵛ (sym (trans (param-mval-eq ⋄ t) (sub-empty-eq t γ)))

eval-p-eq : (γ : GCM.MEnv Γ) → (δᴹ : M.MEnv Δ) → (W : Γ ⊢ᵛ `𝓅) → M.eval (wk-val wk-emp (eval-p γ W)) δᴹ ≡ M.eval W (gcmenv-to-menv γ wkext-id)
eval-p-eq γ δᴹ V = trans (eval-omval-emp-eq δᴹ (eval-p γ V)) (eval-p-omval-eq γ V)

gcm-eval-closed-param-idem : (γ : GCM.MEnv Γ) → (V : ε ⊢ᵛ `𝓅) → (GCM.eval γ (wk-val wk-emp V)) ≡ (wk-val wk-emp V)
gcm-eval-closed-param-idem γ (param t) = refl

eval-p-idem : (γ : GCM.MEnv Γ) → (V : ε ⊢ᵛ `𝓅) → V ≡ eval-p γ (wk-val wk-emp V)
eval-p-idem γ (param t) = cong param (close-close-param γ t)

lookup-label-step : (i : Γ ∋ `ℓ) → (γ : GCM.MEnv Γ) → (W : ε ⊢ᵛ `𝓅) → (V : Γ ⊢ᵛ X) → lookup-label i W γ ≡ lookup-label (there i) W (γ · V)
lookup-label-step here (γ · x) W V = refl
lookup-label-step here (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) W V = refl
lookup-label-step (there i) (γ · x) W V = refl
lookup-label-step (there i) (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) W V = refl


lookup-label-eq : (i : Γ ∋ `ℓ) → (W : Γ ⊢ᵛ `𝓅) → (γ : GCM.MEnv Γ) → jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)) ≡ gcmcstate-to-mcstate (lookup-label i (eval-p γ W) γ)
lookup-label-eq here W (γ · Syntax.var i) =
  let
    IH : jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (M.eval (wk-val wk-emp (eval-p (γ · var i) W)) (gcmenv-to-menv γ WkExt.wkext-id)) ≡ gcmcstate-to-mcstate (lookup-label i (eval-p γ (wk-val wk-emp (eval-p (γ · var i) W))) γ)
    IH = lookup-label-eq i (wk-val wk-emp (eval-p (γ · var i) W)) γ
    a₀ : (omval-to-mval γ (var i)) ≡ omval-to-mval γ (GCM.lookup i γ)
    a₀ = omval-gcm-lookup-eq γ i
    a : (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) ≡ (omval-to-mval γ (var i))
    a = sym (trans a₀ (omval-l-val-lookup γ i))
    b : (M.eval (wk-val wk-emp (eval-p (γ · var i) W)) (gcmenv-to-menv γ WkExt.wkext-id)) ≡ (M.eval W (gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i)))
    b = eval-p-eq (γ · var i) (gcmenv-to-menv γ WkExt.wkext-id) W
    d : (lookup-label i (eval-p γ (wk-val wk-emp (eval-p (γ · var i) W))) γ) ≡ (lookup-label i (eval-p (γ · var i) W) γ)
    d = cong (λ x → (lookup-label i x γ)) (sym (eval-p-idem γ (eval-p (γ · var i) W)))
    goal₀ : jump-to-state (omval-to-mval γ (var i)) (M.eval (wk-val wk-emp (eval-p (γ · var i) W)) (gcmenv-to-menv γ WkExt.wkext-id)) ≡ gcmcstate-to-mcstate (lookup-label i (eval-p γ (wk-val wk-emp (eval-p (γ · var i) W))) γ)
    goal₀ = subst (λ x → jump-to-state x (M.eval (wk-val wk-emp (eval-p (γ · var i) W)) (gcmenv-to-menv γ WkExt.wkext-id)) ≡ gcmcstate-to-mcstate (lookup-label i (eval-p γ (wk-val wk-emp (eval-p (γ · var i) W))) γ)) a IH
    goal : jump-to-state (omval-to-mval γ (var i)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i))) ≡ gcmcstate-to-mcstate (lookup-label i (eval-p (γ · var i) W) γ)
    goal = subst₂ (λ x y → jump-to-state (omval-to-mval γ (var i)) x ≡ gcmcstate-to-mcstate y) b d goal₀
  in
  goal
lookup-label-eq here W (γ ·﹝ M ╎ p ╎ K ﹞) =
  let
    a : M.eval (wk-val wk-emp (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W)) (gcmenv-to-menv γ wkext-id) ≡ omval-to-mval γ (GCM.eval γ (wk-val wk-emp (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W)))
    a = sym (omval-p-val-eval γ p (wk-val wk-emp (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W)))

    b = eval-p-eq (γ ·﹝ M ╎ p ╎ K ﹞) (gcmenv-to-menv γ wkext-id) W

    c : (GCM.eval γ (wk-val wk-emp (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W))) ≡ (wk-val wk-emp (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W))
    c = gcm-eval-closed-param-idem γ (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W)

    d : M.eval W (gcmenv-to-menv γ WkExt.wkext-id · jumpᵛ M (gcmenv-to-menv γ WkExt.wkext-id) (gcmcstack-to-mcstack γ p K)) ≡ omval-to-mval γ (wk-val wk-emp (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W))
    d = trans (sym b) (trans a (cong (omval-to-mval γ) c))

    goal : ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · M.eval W (gcmenv-to-menv γ WkExt.wkext-id · jumpᵛ M (gcmenv-to-menv γ WkExt.wkext-id) (gcmcstack-to-mcstack γ p K)) ╎ gcmcstack-to-mcstack γ p K ⟩ ≡
           ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (wk-val wk-emp (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W)) ╎ gcmcstack-to-mcstack (γ · wk-val wk-emp (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W)) (WkExt.wkext-wk p) K ⟩
    goal = cong₂ (λ x y → ⟨ M ╎ x ╎ y ⟩) (cong (gcmenv-to-menv γ WkExt.wkext-id ·_) d) (sym (gcstackeq (menv-wk-omval (menv-id γ) (wk-val wk-emp (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W))) (WkExt.wkext-wk p) p K))
  in
  goal
lookup-label-eq (there i) W (γ · V) =
  let
    IH : jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (M.eval (wk-val wk-emp (eval-p (γ · V) W)) (gcmenv-to-menv γ WkExt.wkext-id)) ≡ gcmcstate-to-mcstate (lookup-label i (eval-p γ (wk-val wk-emp (eval-p (γ · V) W))) γ)
    IH = lookup-label-eq i (wk-val wk-emp (eval-p (γ · V) W)) γ

    a : (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) ≡ (M.lookup (there i) (gcmenv-to-menv γ wkext-id · omval-to-mval γ V))
    a = refl
    b : (M.eval (wk-val wk-emp (eval-p (γ · V) W)) (gcmenv-to-menv γ WkExt.wkext-id)) ≡ (M.eval W (gcmenv-to-menv γ wkext-id · omval-to-mval γ V))
    b = eval-p-eq (γ · V) (gcmenv-to-menv γ WkExt.wkext-id) W
    c : lookup-label i (eval-p (γ · V) W) γ ≡ lookup-label (there i) (eval-p (γ · V) W) (γ · V)
    c = lookup-label-step i γ (eval-p (γ · V) W) V
    d : (lookup-label i (eval-p γ (wk-val wk-emp (eval-p (γ · V) W))) γ) ≡ (lookup-label (there i) (eval-p (γ · V) W) (γ · V))
    d = subst (λ x → lookup-label i x γ ≡ lookup-label (there i) (eval-p (γ · V) W) (γ · V)) (eval-p-idem γ (eval-p (γ · V) W)) c

    goal : jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (M.eval W (gcmenv-to-menv γ wkext-id · omval-to-mval γ V)) ≡ gcmcstate-to-mcstate (lookup-label (there i) (eval-p (γ · V) W) (γ · V))
    goal = subst₂ (λ x y → jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) x ≡ gcmcstate-to-mcstate y) b d IH
  in
  goal
lookup-label-eq (there i) W (γ ·﹝ M ╎ p ╎ K ﹞) =
  let
    IH : jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (M.eval (wk-val wk-emp (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W)) (gcmenv-to-menv γ WkExt.wkext-id)) ≡ gcmcstate-to-mcstate (lookup-label i (eval-p γ (wk-val wk-emp (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W))) γ)
    IH = lookup-label-eq i (wk-val wk-emp (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W)) γ
    b : (M.eval (wk-val wk-emp (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W)) (gcmenv-to-menv γ WkExt.wkext-id)) ≡ (M.eval W (gcmenv-to-menv γ WkExt.wkext-id · jumpᵛ M (gcmenv-to-menv γ WkExt.wkext-id) (gcmcstack-to-mcstack γ p K)))
    b = eval-p-eq (γ ·﹝ M ╎ p ╎ K ﹞) (gcmenv-to-menv γ WkExt.wkext-id) W
    d : (lookup-label i (eval-p γ (wk-val wk-emp (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W))) γ) ≡ (lookup-label i (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W) γ)
    d = subst (λ x → (lookup-label i x γ) ≡ (lookup-label i (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W) γ)) (eval-p-idem γ (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W)) refl
    goal : jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id · jumpᵛ M (gcmenv-to-menv γ WkExt.wkext-id) (gcmcstack-to-mcstack γ p K))) ≡ gcmcstate-to-mcstate (lookup-label i (eval-p (γ ·﹝ M ╎ p ╎ K ﹞) W) γ)
    goal = subst₂ (λ x y → jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) x ≡ gcmcstate-to-mcstate y) b d IH
  in
  goal

{-
lookup-label-eq (there i) (Syntax.var i₂) (γ · x) =
  let
    IH = lookup-label-eq i {!!} γ
    goal : jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (M.lookup i₂ (gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ x)) ≡ gcmcstate-to-mcstate (lookup-label i (param (lookup-param (γ · x) i₂)) γ)
    goal = {!!}
  in
  goal
lookup-label-eq (there i) (Syntax.param t) (γ · x) =
  let
    IH = lookup-label-eq i (wk-val wk-emp (param (close-param (γ · x) t))) γ
    a : (paramᵛ (sub-p unparam (Sub.sub-ex (menv-sub (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval γ x)) t)) ≡ (M.eval (param (wk-p wk-emp (close-param (γ · x) t))) (gcmenv-to-menv γ WkExt.wkext-id))
    a = {!!}
    b : (param (close-param (γ · x) t)) ≡ (eval-p γ (param (wk-p wk-emp (close-param (γ · x) t))))
    b = {!!}
    goal : jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (paramᵛ (sub-p unparam (Sub.sub-ex (menv-sub (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval γ x)) t)) ≡ gcmcstate-to-mcstate (lookup-label i (param (close-param (γ · x) t)) γ)
    goal = {!!}
  in
  goal
{-
  let
    goal : jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ x)) ≡ gcmcstate-to-mcstate (lookup-label i (eval-p (γ · x) W) γ)
    goal = {!!}
  in
  goal
-}
lookup-label-eq (there i) W (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) = {!!}
-}

lookup-label-wk : (i : Γ ∋ `ℓ) → (W : Γ ⊢ᵛ `𝓅) → (γ : GCM.MEnv Γ) → MProps.WkCState (jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id))) (gcmcstate-to-mcstate (lookup-label i (eval-p γ W) γ))
lookup-label-wk i W γ rewrite lookup-label-eq i W γ = wk-cstate-id

eval-jump-wk : (V : Γ ⊢ᵛ `ℓ) → (W : Γ ⊢ᵛ `𝓅) → (γ : GCM.MEnv Γ) → MProps.WkCState (jump-to-state (M.eval V (gcmenv-to-menv γ WkExt.wkext-id)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id))) (gcmcstate-to-mcstate (GCM.eval-jump V W γ))
eval-jump-wk (var i) W γ = lookup-label-wk i W γ

--------------------------------------------------------------------------
---- lemmas for pmᶜ→ case

lookup-wk : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → WkMVal (omval-to-mval γ (GCM.lookup i γ)) (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id))
lookup-wk (γ · 𝐖) (there i) =
  let
    IH : WkMVal (omval-to-mval γ (GCM.lookup i γ)) (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id))
    IH = lookup-wk γ i
    a : WkMVal (omval-to-mval (γ · 𝐖) (wk-val (Wk.wk-wk wk-id) (GCM.lookup i γ))) (omval-to-mval γ (wk-val wk-id (GCM.lookup i γ)))
    a = omval-wk-drop₁ 𝐖 (GCM.lookup i γ) wk-id γ
    b : WkMVal (omval-to-mval (γ · 𝐖) (wk-val (Wk.wk-wk wk-id) (GCM.lookup i γ))) (omval-to-mval γ (GCM.lookup i γ))
    b = subst (λ x → WkMVal (omval-to-mval (γ · 𝐖) (wk-val (Wk.wk-wk wk-id) (GCM.lookup i γ))) (omval-to-mval γ x)) (wk-val-id-β (GCM.lookup i γ)) a
    goal : WkMVal (omval-to-mval (γ · 𝐖) (wk-val (Wk.wk-wk wk-id) (GCM.lookup i γ))) (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id))
    goal = wk-mval-trans b IH
  in
  goal
lookup-wk (γ ·﹝ M ╎ p ╎ K ﹞) (there i) =
  let
    IH : WkMVal (omval-to-mval γ (GCM.lookup i γ)) (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id))
    IH = lookup-wk γ i
    a : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (wk-val (Wk.wk-wk wk-id) (GCM.lookup i γ))) (omval-to-mval γ (wk-val wk-id (GCM.lookup i γ)))
    a = omval-wk-drop₂ M p K (GCM.lookup i γ) wk-id γ
    b : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (wk-val (Wk.wk-wk wk-id) (GCM.lookup i γ))) (omval-to-mval γ (GCM.lookup i γ))
    b = subst (λ x → WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (wk-val (Wk.wk-wk wk-id) (GCM.lookup i γ))) (omval-to-mval γ x)) (wk-val-id-β (GCM.lookup i γ)) a
    goal : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (wk-val (Wk.wk-wk wk-id) (GCM.lookup i γ))) (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id))
    goal = wk-mval-trans b IH
  in
  goal
lookup-wk (γ · unit) here = wk-unitᵛ
lookup-wk (γ · (inl 𝐕)) here = wk-inlᵛ (omval-wk 𝐕 (menv-wk-omval (menv-id γ) (inl 𝐕)))
lookup-wk (γ · (inr 𝐕)) here = wk-inrᵛ (omval-wk 𝐕 (menv-wk-omval (menv-id γ) (inr 𝐕)))
lookup-wk (γ · pair 𝐕 𝐖) here =
  let
    LHS : WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-val (wk-wk wk-id) 𝐕)) (omval-to-mval γ 𝐕)
    LHS = subst (λ x → WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-val (wk-wk wk-id) 𝐕)) (omval-to-mval γ x)) (wk-val-id-β 𝐕) (omval-wk-drop₁ (pair 𝐕 𝐖) 𝐕 wk-id γ)

    RHS : WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-val (wk-wk wk-id) 𝐖)) (omval-to-mval γ 𝐖)
    RHS = subst (λ x → WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-val (wk-wk wk-id) 𝐖)) (omval-to-mval γ x)) (wk-val-id-β 𝐖) (omval-wk-drop₁ (pair 𝐕 𝐖) 𝐖 wk-id γ)
  in
  wk-pairᵛ LHS RHS
lookup-wk (γ · lam M) here = wk-cloᵛ (wk-wk wk-id) refl (wk-menv-wk (omval-to-mval γ (lam M)) wk-menv-id)
lookup-wk (γ · var i) here = wk-mval-id
lookup-wk (γ · param c) here rewrite param-wk-drop₁ (param c) c wk-id γ = wk-paramᵛ
lookup-wk (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here = wk-jumpᵛ wk-id (sym (wk-comp-id-β x)) wk-menv-id wk-cstack-id


eval-wk : (γ : GCM.MEnv Γ) → (W : Γ ⊢ᵛ X) → WkMVal (omval-to-mval γ (GCM.eval γ W)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id))
eval-wk γ (var i) = lookup-wk γ i
eval-wk γ (lam M) = wk-mval-id
eval-wk γ (pair V W) = wk-pairᵛ (eval-wk γ V) (eval-wk γ W)
eval-wk γ (inl V) = wk-inlᵛ (eval-wk γ V)
eval-wk γ (inr V) = wk-inrᵛ (eval-wk γ V)
eval-wk γ unit = wk-mval-id
eval-wk γ (param t) rewrite param-mval-eq γ t = wk-paramᵛ


proj₁-wk-mval-wk : (𝐖 : Val Γ (X `× Y)) → (γ : GCM.MEnv Γ) →  WkMVal (omval-to-mval γ (GCM.proj₁-val γ 𝐖)) (M.proj₁-val (omval-to-mval γ 𝐖))
proj₁-wk-mval-wk (pair 𝐕 𝐖) ⋄ = wk-mval-id
proj₁-wk-mval-wk (pair 𝐕 𝐖) (γ · x) = wk-mval-id
proj₁-wk-mval-wk (pair 𝐕 𝐖) (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) = wk-mval-id
proj₁-wk-mval-wk (var here) (γ · pair 𝐕 𝐖) =
  let
    IH = proj₁-wk-mval-wk (pair 𝐕 𝐖) γ
    a : WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-val (Wk.wk-wk wk-id) 𝐕)) (omval-to-mval γ (wk-val wk-id 𝐕))
    a = omval-wk-drop₁ (pair 𝐕 𝐖) 𝐕 wk-id γ
    b : WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-val (Wk.wk-wk wk-id) 𝐕)) (omval-to-mval γ 𝐕)
    b = subst (λ x → WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-val (Wk.wk-wk wk-id) 𝐕)) (omval-to-mval γ x)) (wk-val-id-β 𝐕) a
  in
  wk-mval-trans b IH
proj₁-wk-mval-wk (var here) (γ · var i) =
  let
    a : WkMVal (omval-to-mval (γ · var i) (GCM.proj₁-val (γ · var i) (var here))) (omval-to-mval γ (wk-val wk-id (GCM.proj₁-val γ (var i))))
    a = omval-wk-drop₁ (var i) (GCM.proj₁-val γ (var i)) wk-id γ
    c : WkMVal (omval-to-mval (γ · var i) (GCM.proj₁-val (γ · var i) (var here))) (omval-to-mval γ (GCM.proj₁-val γ (var i)))
    c = subst (λ x → WkMVal (omval-to-mval (γ · var i) (GCM.proj₁-val (γ · var i) (var here))) (omval-to-mval γ x)) (wk-val-id-β (GCM.proj₁-val γ (var i))) a
  in
  wk-mval-trans c (proj₁-wk-mval-wk (var i) γ)
proj₁-wk-mval-wk (var (there i)) (γ · 𝐖) =
  let
    a : WkMVal (omval-to-mval (γ · 𝐖) (GCM.proj₁-val (γ · 𝐖) (var (there i)))) (omval-to-mval γ (wk-val wk-id (GCM.proj₁-val γ (var i))))
    a = omval-wk-drop₁ 𝐖 (GCM.proj₁-val γ (var i)) wk-id γ
    c : WkMVal (omval-to-mval (γ · 𝐖) (GCM.proj₁-val (γ · 𝐖) (var (there i)))) (omval-to-mval γ (GCM.proj₁-val γ (var i)))
    c = subst (λ x → WkMVal (omval-to-mval (γ · 𝐖) (GCM.proj₁-val (γ · 𝐖) (var (there i)))) (omval-to-mval γ x)) (wk-val-id-β (GCM.proj₁-val γ (var i))) a
  in
  wk-mval-trans c (proj₁-wk-mval-wk (var i) γ)
proj₁-wk-mval-wk (var (there i)) (γ ·﹝ M ╎ p ╎ K ﹞) =
  let
    a : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (GCM.proj₁-val (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)))) (omval-to-mval γ (wk-val wk-id (GCM.proj₁-val γ (var i))))
    a = omval-wk-drop₂ M p K (GCM.proj₁-val γ (var i)) wk-id γ
    c : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (GCM.proj₁-val (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)))) (omval-to-mval γ (GCM.proj₁-val γ (var i)))
    c = subst (λ x → WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (GCM.proj₁-val (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)))) (omval-to-mval γ x)) (wk-val-id-β (GCM.proj₁-val γ (var i))) a
  in
  wk-mval-trans c (proj₁-wk-mval-wk (var i) γ)

proj₂-wk-mval-wk : (𝐖 : Val Γ (X `× Y)) → (γ : GCM.MEnv Γ) →  WkMVal (omval-to-mval γ (GCM.proj₂-val γ 𝐖)) (M.proj₂-val (omval-to-mval γ 𝐖))
proj₂-wk-mval-wk (pair 𝐕 𝐖) ⋄ = wk-mval-id
proj₂-wk-mval-wk (pair 𝐕 𝐖) (γ · x) = wk-mval-id
proj₂-wk-mval-wk (pair 𝐕 𝐖) (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) = wk-mval-id
proj₂-wk-mval-wk (var here) (γ · pair 𝐕 𝐖) =
  let
    IH = proj₂-wk-mval-wk (pair 𝐕 𝐖) γ
    a : WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-val (Wk.wk-wk wk-id) 𝐖)) (omval-to-mval γ (wk-val wk-id 𝐖))
    a = omval-wk-drop₁ (pair 𝐕 𝐖) 𝐖 wk-id γ
    b : WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-val (Wk.wk-wk wk-id) 𝐖)) (omval-to-mval γ 𝐖)
    b = subst (λ x → WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-val (Wk.wk-wk wk-id) 𝐖)) (omval-to-mval γ x)) (wk-val-id-β 𝐖) a
  in
  wk-mval-trans b IH
proj₂-wk-mval-wk (var here) (γ · var i) =
  let
    a : WkMVal (omval-to-mval (γ · var i) (GCM.proj₂-val (γ · var i) (var here))) (omval-to-mval γ (wk-val wk-id (GCM.proj₂-val γ (var i))))
    a = omval-wk-drop₁ (var i) (GCM.proj₂-val γ (var i)) wk-id γ
    c : WkMVal (omval-to-mval (γ · var i) (GCM.proj₂-val (γ · var i) (var here))) (omval-to-mval γ (GCM.proj₂-val γ (var i)))
    c = subst (λ x → WkMVal (omval-to-mval (γ · var i) (GCM.proj₂-val (γ · var i) (var here))) (omval-to-mval γ x)) (wk-val-id-β (GCM.proj₂-val γ (var i))) a
  in
  wk-mval-trans c (proj₂-wk-mval-wk (var i) γ)
proj₂-wk-mval-wk (var (there i)) (γ · 𝐖) =
  let
    a : WkMVal (omval-to-mval (γ · 𝐖) (GCM.proj₂-val (γ · 𝐖) (var (there i)))) (omval-to-mval γ (wk-val wk-id (GCM.proj₂-val γ (var i))))
    a = omval-wk-drop₁ 𝐖 (GCM.proj₂-val γ (var i)) wk-id γ
    c : WkMVal (omval-to-mval (γ · 𝐖) (GCM.proj₂-val (γ · 𝐖) (var (there i)))) (omval-to-mval γ (GCM.proj₂-val γ (var i)))
    c = subst (λ x → WkMVal (omval-to-mval (γ · 𝐖) (GCM.proj₂-val (γ · 𝐖) (var (there i)))) (omval-to-mval γ x)) (wk-val-id-β (GCM.proj₂-val γ (var i))) a
  in
  wk-mval-trans c (proj₂-wk-mval-wk (var i) γ)
proj₂-wk-mval-wk (var (there i)) (γ ·﹝ M ╎ p ╎ K ﹞) =
  let
    a : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (GCM.proj₂-val (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)))) (omval-to-mval γ (wk-val wk-id (GCM.proj₂-val γ (var i))))
    a = omval-wk-drop₂ M p K (GCM.proj₂-val γ (var i)) wk-id γ
    c : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (GCM.proj₂-val (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)))) (omval-to-mval γ (GCM.proj₂-val γ (var i)))
    c = subst (λ x → WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (GCM.proj₂-val (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)))) (omval-to-mval γ x)) (wk-val-id-β (GCM.proj₂-val γ (var i))) a
  in
  wk-mval-trans c (proj₂-wk-mval-wk (var i) γ)

eval₁-wk : (γ : GCM.MEnv Γ) → (W : Γ ⊢ᵛ (X `× Y)) → WkMVal (omval-to-mval γ (GCM.proj₁-val γ (GCM.eval γ W))) (M.proj₁-val (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)))
eval₁-wk γ W =
  let
    ek : WkMVal (omval-to-mval γ (GCM.proj₁-val γ (GCM.eval γ W))) (M.proj₁-val (omval-to-mval γ (GCM.eval γ W)))
    ek = proj₁-wk-mval-wk (GCM.eval γ W) γ
    goal : WkMVal (omval-to-mval γ (GCM.proj₁-val γ (GCM.eval γ W))) (M.proj₁-val (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)))
    goal = wk-mval-trans ek (proj₁-wk (omval-to-mval γ (GCM.eval γ W)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)) (eval-wk γ W))
  in
  goal

eval₂-wk : (γ : GCM.MEnv Γ) → (W : Γ ⊢ᵛ (X `× Y)) → WkMVal (omval-to-mval (γ · GCM.proj₁-val γ (GCM.eval γ W)) (wk-val (Wk.wk-wk wk-id) (GCM.proj₂-val γ (GCM.eval γ W)))) (M.proj₂-val (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)))
eval₂-wk γ W =
  let
    ek : WkMVal (omval-to-mval γ (GCM.proj₂-val γ (GCM.eval γ W))) (M.proj₂-val (omval-to-mval γ (GCM.eval γ W)))
    ek = proj₂-wk-mval-wk (GCM.eval γ W) γ
    a : WkMVal (omval-to-mval γ (GCM.proj₂-val γ (GCM.eval γ W))) (M.proj₂-val (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)))
    a = wk-mval-trans ek (proj₂-wk (omval-to-mval γ (GCM.eval γ W)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)) (eval-wk γ W))
    b : WkMVal (omval-to-mval (γ · GCM.proj₁-val γ (GCM.eval γ W)) (wk-val (Wk.wk-wk wk-id) (GCM.proj₂-val γ (GCM.eval γ W)))) (omval-to-mval γ (wk-val wk-id (GCM.proj₂-val γ (GCM.eval γ W))))
    b = omval-wk-drop₁ (GCM.proj₁-val γ (GCM.eval γ W)) (GCM.proj₂-val γ (GCM.eval γ W)) wk-id γ
    c : WkMVal (omval-to-mval (γ · GCM.proj₁-val γ (GCM.eval γ W)) (wk-val (Wk.wk-wk wk-id) (GCM.proj₂-val γ (GCM.eval γ W)))) (omval-to-mval γ (GCM.proj₂-val γ (GCM.eval γ W)))
    c = subst (λ x → WkMVal (omval-to-mval (γ · GCM.proj₁-val γ (GCM.eval γ W)) (wk-val (Wk.wk-wk wk-id) (GCM.proj₂-val γ (GCM.eval γ W)))) (omval-to-mval γ x)) (wk-val-id-β (GCM.proj₂-val γ (GCM.eval γ W))) b
    goal : WkMVal (omval-to-mval (γ · GCM.proj₁-val γ (GCM.eval γ W)) (wk-val (Wk.wk-wk wk-id) (GCM.proj₂-val γ (GCM.eval γ W)))) (M.proj₂-val (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)))
    goal = wk-mval-trans c a
  in
  goal

--------------------------------------------------------------------------
---- lemmas for app→ case

ctx-clo-to-comp-wk : (γ : GCM.MEnv Γ) → (𝐖 : Val Γ (X `⇒ Y)) → Γ ⊇ proj₁ (clo-to-comp (omval-to-mval γ 𝐖))
ctx-clo-to-comp-wk ⋄ (lam M) = Wk.wk-ε
ctx-clo-to-comp-wk (γ · _) (lam M) = wk-id
ctx-clo-to-comp-wk (γ · 𝐖) (var here) = wk-wk (ctx-clo-to-comp-wk γ 𝐖)
ctx-clo-to-comp-wk (γ · _) (var (there i)) = wk-wk (ctx-clo-to-comp-wk γ (var i))
ctx-clo-to-comp-wk (γ ·﹝ _ ╎ _ ╎ _ ﹞) (lam M) = wk-id
ctx-clo-to-comp-wk (γ ·﹝ _ ╎ _ ╎ _ ﹞) (var (there i)) = wk-wk (ctx-clo-to-comp-wk γ (var i))


clo-gc-lookup-gc : (γ : GCM.MEnv Γ) → (i : Γ ∋ (X `⇒ Y)) → {π : Γ ⊇ Δ} → (p : WkExt π) → (EvalGC.Ψ-gc (lookup-gc γ p i)) ⊇ (proj₁ (clo-to-comp (omval-to-mval γ (var i))))
clo-gc-lookup-gc ⋄ () {π = π} wkext-id
clo-gc-lookup-gc (γ · 𝐖) (there i) {π = wk-cong π} wkext-id = wk-trans (lookup-gc-id-next γ 𝐖 i) (clo-gc-lookup-gc γ i {π = wk-id} wkext-id)
clo-gc-lookup-gc (γ ·﹝ M ╎ r ╎ K ﹞) (there i) {π = wk-cong π} wkext-id = wk-trans (lookup-gc-l-next γ M r K i) (clo-gc-lookup-gc γ i wkext-id)
clo-gc-lookup-gc (γ · lam M) here {π = π} wkext-id = wk-wk wk-id
clo-gc-lookup-gc (γ · var i) here {π = wk-cong π} wkext-id = wk-trans (lookup-gc-id-next γ (var i) i) (clo-gc-lookup-gc γ i wkext-id)
clo-gc-lookup-gc (γ · unit) (there i) (wkext-wk p) = clo-gc-lookup-gc γ i p
clo-gc-lookup-gc (γ · pair 𝐖 𝐖₁) (there i) (wkext-wk p) = clo-gc-lookup-gc γ i p
clo-gc-lookup-gc (γ · inl 𝐖) (there i) (wkext-wk p) = clo-gc-lookup-gc γ i p
clo-gc-lookup-gc (γ · inr 𝐖) (there i) (wkext-wk p) = clo-gc-lookup-gc γ i p
clo-gc-lookup-gc (γ · lam M) (there i) (wkext-wk p) = clo-gc-lookup-gc γ i p
clo-gc-lookup-gc (γ · var i₂) (there i) (wkext-wk p) = clo-gc-lookup-gc γ i p
clo-gc-lookup-gc (γ · param c) (there i) (wkext-wk p) = clo-gc-lookup-gc γ i p
clo-gc-lookup-gc (γ · lam M) here (wkext-wk p) = wk-id
clo-gc-lookup-gc (γ · var i) here (wkext-wk p) = clo-gc-lookup-gc γ i p
clo-gc-lookup-gc (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) (wkext-wk p) = clo-gc-lookup-gc γ i p


ctx-wk-clo : (γ : GCM.MEnv Γ) → (i : Γ ∋ (X `⇒ Y)) → Γ ⊇ (proj₁ (clo-to-comp (M.lookup i (gcmenv-to-menv γ wkext-id))))
ctx-wk-clo {Γ = Γ ∙ X} (γ · 𝐖) (there i) = wk-wk (ctx-wk-clo γ i)
ctx-wk-clo (γ · lam M) here = wk-wk wk-id
ctx-wk-clo {Γ = Γ ∙ (X `⇒ Y)} (γ · var i) here = wk-wk (ctx-clo-to-comp-wk γ (var i))
ctx-wk-clo (γ ·﹝ M ╎ p ╎ K ﹞) (there i) = wk-wk (ctx-wk-clo γ i)


clo-gc-eq : (γ : GCM.MEnv Γ) → (i : Γ ∋ (X `⇒ Y)) → (clo-to-comp (omval-to-mval γ (var i))) ≡ (clo-to-comp (M.lookup i (gcmenv-to-menv γ {π = wk-id} wkext-id)))
clo-gc-eq ⋄ ()
clo-gc-eq (γ · _) here = refl
clo-gc-eq (γ · 𝐖) (there i) = clo-gc-eq γ i
clo-gc-eq (γ ·﹝ M ╎ p ╎ K ﹞) (there i) = clo-gc-eq γ i


clo-gc : (γ : GCM.MEnv Γ) → (V : Γ ⊢ᵛ (X `⇒ Y)) → {π : Γ ⊇ Δ} → (p : WkExt π)
         →   Σ[ ρ ∈ (EvalGC.Ψ-gc (eval-gc γ p V) ⊇ proj₁ (clo-to-comp (M.eval V (gcmenv-to-menv γ {π = wk-id} wkext-id)))) ] (
                    ((lam-to-comp (EvalGC.ψ-gc (eval-gc γ p V)) (EvalGC.result (eval-gc γ p V))) ≡ (wk-comp (wk-cong ρ) (proj₁ (proj₂ (clo-to-comp (M.eval V (gcmenv-to-menv γ {π = wk-id} wkext-id)))))) )
               × (WkMEnv ρ (gcmenv-to-menv (EvalGC.ψ-gc (eval-gc γ p V)) {π = wk-id} wkext-id) (proj₂ (proj₂ (clo-to-comp (M.eval V (gcmenv-to-menv γ {π = wk-id} wkext-id))))))
              )
clo-gc γ (lam M) p = wk-id , sym (wk-comp-id-β M) , wk-menv-id

clo-gc {Γ ∙ X} (γ · 𝐖) (Syntax.var (there i)) {π = wk-cong π} wkext-id =
  let
    IH = clo-gc γ (var i) {π = π} wkext-id
    IHa : (EvalGC.Ψ-gc (lookup-gc γ WkExt.wkext-id i)) ⊇ (proj₁ (clo-to-comp (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id))))
    IHa = proj₁ IH
    IHb :   lam-to-comp (EvalGC.ψ-gc (lookup-gc γ WkExt.wkext-id i)) (EvalGC.result (lookup-gc γ WkExt.wkext-id i))
          ≡ wk-comp (Wk.wk-cong IHa) (proj₁ (proj₂ (clo-to-comp (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)))))
    IHb = proj₁ (proj₂ IH)
    IHc : WkMEnv IHa (gcmenv-to-menv (EvalGC.ψ-gc (lookup-gc γ WkExt.wkext-id i)) WkExt.wkext-id) (proj₂ (proj₂ (clo-to-comp (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)))))
    IHc = proj₂ (proj₂ IH)

    a-goal : (Γ ∙ X) ⊇ (proj₁ (clo-to-comp (M.lookup i (gcmenv-to-menv γ {π = wk-id} WkExt.wkext-id))))
    a-goal = wk-wk IHa

    b-goal :   lam-to-comp (γ · 𝐖) (wk-val (wk-wk wk-id) (GCM.lookup i γ)) ≡ wk-comp (wk-cong a-goal) (proj₁ (proj₂ (clo-to-comp (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)))))
    b-goal = trans (sym (lam-to-comp-comm (γ · 𝐖) γ i (menv-wk-omval (menv-id γ) 𝐖))) (cong (wk-comp (wk-cong (wk-wk wk-id))) IHb)
    mx₀ : WkMEnv wk-id (gcmenv-to-menv γ WkExt.wkext-id) (gcmenv-to-menv (EvalGC.ψ-gc (lookup-gc γ WkExt.wkext-id i)) WkExt.wkext-id)
    mx₀ = wk-menv-id
    c-goal : WkMEnv a-goal (gcmenv-to-menv γ wkext-id · omval-to-mval γ 𝐖) (proj₂ (proj₂ (clo-to-comp (M.lookup i (gcmenv-to-menv γ wkext-id)))))
    c-goal = wk-MEnvᴹ-trans (wk-menv-wk (omval-to-mval γ 𝐖) mx₀) IHc
  in
  a-goal , b-goal , c-goal

clo-gc (γ · unit) (Syntax.var (there i)) (wkext-wk p) = clo-gc γ (Syntax.var i) p
clo-gc (γ · pair 𝐖 𝐖₁) (Syntax.var (there i)) (wkext-wk p) = clo-gc γ (Syntax.var i) p
clo-gc (γ · inl 𝐖) (Syntax.var (there i)) (wkext-wk p) = clo-gc γ (Syntax.var i) p
clo-gc (γ · inr 𝐖) (Syntax.var (there i)) (wkext-wk p) = clo-gc γ (Syntax.var i) p
clo-gc (γ · lam M) (Syntax.var (there i)) (wkext-wk p) = clo-gc γ (Syntax.var i) p
clo-gc (γ · var i₂) (Syntax.var (there i)) (wkext-wk p) = clo-gc γ (Syntax.var i) p
clo-gc (γ · param c) (Syntax.var (there i)) (wkext-wk p) = clo-gc γ (Syntax.var i) p

clo-gc (γ · lam M) (Syntax.var here) wkext-id = wk-wk wk-id , refl , wk-menv-wk (omval-to-mval γ (lam M)) wk-menv-id
clo-gc (γ · lam M) (Syntax.var here) (wkext-wk p) = wk-id , sym (wk-comp-id-β M) , wk-menv-id
clo-gc (γ · var i) (Syntax.var here) wkext-id rewrite (clo-gc-eq γ i) =
  let
    IH = clo-gc γ (var i) {π = wk-id} wkext-id
    IHa : (EvalGC.Ψ-gc (lookup-gc γ WkExt.wkext-id i)) ⊇ (proj₁ (clo-to-comp (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id))))
    IHa = proj₁ IH
    IHb :   lam-to-comp (EvalGC.ψ-gc (lookup-gc γ WkExt.wkext-id i)) (EvalGC.result (lookup-gc γ WkExt.wkext-id i))
          ≡ wk-comp (Wk.wk-cong IHa) (proj₁ (proj₂ (clo-to-comp (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)))))
    IHb = proj₁ (proj₂ IH)
    IHc = proj₂ (proj₂ IH)

    b-goal₀ : (lam-to-comp γ (var i)) ≡ (lam-to-comp γ (GCM.lookup i γ))
    b-goal₀ = lam-to-comp-lookup γ i

    b-goal : wk-comp (wk-cong (wk-wk wk-id)) (lam-to-comp γ (var i)) ≡ wk-comp (wk-cong (wk-wk IHa)) (proj₁ (proj₂ (clo-to-comp (M.lookup i (gcmenv-to-menv γ wkext-id)))))
    b-goal = trans (cong (wk-comp (wk-cong (wk-wk wk-id))) b-goal₀) (cong (wk-comp (wk-cong (wk-wk wk-id))) IHb)
  in
  wk-wk IHa , b-goal , wk-menv-wk (omval-to-mval γ (var i)) IHc
clo-gc (γ · var i) (Syntax.var here) (wkext-wk p) rewrite (clo-gc-eq γ i) = clo-gc γ (var i) p
clo-gc {Γ = Γ ∙ `ℓ} (γ ·﹝ M ╎ p₁ ╎ K ﹞) (Syntax.var (there i)) wkext-id =
  let
    IH = clo-gc γ (var i) {π = wk-id} wkext-id
    IHa : (EvalGC.Ψ-gc (lookup-gc γ WkExt.wkext-id i)) ⊇ (proj₁ (clo-to-comp (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id))))
    IHa = proj₁ IH
    IHb : lam-to-comp (EvalGC.ψ-gc (lookup-gc γ WkExt.wkext-id i)) (EvalGC.result (lookup-gc γ WkExt.wkext-id i))
             ≡ wk-comp (Wk.wk-cong (proj₁ (clo-gc γ (var i) WkExt.wkext-id))) (proj₁ (proj₂ (clo-to-comp (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)))))
    IHb = proj₁ (proj₂ IH)
    IHc : WkMEnv IHa (gcmenv-to-menv (EvalGC.ψ-gc (lookup-gc γ WkExt.wkext-id i)) WkExt.wkext-id) (proj₂ (proj₂ (clo-to-comp (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)))))
    IHc = proj₂ (proj₂ IH)

    b-goal₀ : lam-to-comp (γ ·﹝ M ╎ p₁ ╎ K ﹞) (wk-val (wk-wk wk-id) (GCM.lookup i γ)) ≡ wk-comp (wk-cong (wk-wk wk-id)) (lam-to-comp γ (GCM.lookup i γ))
    b-goal₀ = sym (lam-to-comp-comm (γ ·﹝ M ╎ p₁ ╎ K ﹞) γ i (menv-wk-jump (menv-id γ) M p₁ K))
    b-goal :   lam-to-comp (EvalGC.ψ-gc (lookup-gc (γ ·﹝ M ╎ p₁ ╎ K ﹞) {π = wk-id} WkExt.wkext-id (there i))) (EvalGC.result (lookup-gc (γ ·﹝ M ╎ p₁ ╎ K ﹞) {π = wk-id} WkExt.wkext-id (there i)))
             ≡ wk-comp (wk-cong (wk-wk IHa)) (proj₁ (proj₂ (clo-to-comp (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)))))
    b-goal = trans b-goal₀ (cong (wk-comp (wk-cong (wk-wk wk-id))) IHb)
  in
  wk-wk IHa , b-goal , wk-menv-wk (jumpᵛ M (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ p₁ K)) IHc
clo-gc (γ ·﹝ M ╎ p₁ ╎ K ﹞) (Syntax.var (there i)) (wkext-wk p) = clo-gc γ (var i) p

--------------------------------------------------------------------------
---- lemmas for case→ case

case-wkc₀ : (γ : GCM.MEnv Γ) → (V : Val Γ (X `+ Y)) → (t : ValTerm V) → (M : (Γ ∙ X) ⊢ᶜ Z) → (N : (Γ ∙ Y) ⊢ᶜ Z) → {π : Γ ⊇ Δ} → (p : WkExt π) → (K : GCM.CStack Δ Z)
           → (M.eval-case₀ (omval-to-mval γ V) M N (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ p K)) ≡ (gcmcstate-to-mcstate (GCM.eval-case₀ γ V t M N p K))
case-wkc₀ γ (inl V) (is-inl 𝐕) M N p K rewrite (gcstackeq (menv-wk-omval (menv-id γ) V) (WkExt.wkext-wk p) p K) = refl
case-wkc₀ γ (inr V) (is-inr 𝐕) M N p K rewrite (gcstackeq (menv-wk-omval (menv-id γ) V) (WkExt.wkext-wk p) p K) = refl

eval-case₀-wk : {𝐕 𝐖 : MVal (X `+ Y)} → WkMVal 𝐕 𝐖 → (M : (Γ ∙ X) ⊢ᶜ Z) → (N : (Γ ∙ Y) ⊢ᶜ Z) → (γ : M.MEnv Γ) → (K : M.CStack Z) → WkCState (M.eval-case₀ 𝐕 M N γ K) (M.eval-case₀ 𝐖 M N γ K)
eval-case₀-wk (wk-inlᵛ wkm) M N γ K = wk-cstate-comp wk-id (sym (wk-comp-id-β M)) (wk-menv-cong wkm wk-menv-id) wk-cstack-id
eval-case₀-wk (wk-inrᵛ wkm) M N γ K = wk-cstate-comp wk-id (sym (wk-comp-id-β N)) (wk-menv-cong wkm wk-menv-id) wk-cstack-id

eval-sum-wk : (γ : GCM.MEnv Γ) → (𝐕 : Val Γ (X `+ Y)) → WkMVal (omval-to-mval γ (wk-val (proj₁ (proj₂ (eval-sum γ 𝐕))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ 𝐕))))))) (omval-to-mval γ 𝐕)
eval-sum-wk γ (inl 𝐕) rewrite wk-val-id-β 𝐕 = wk-mval-id
eval-sum-wk γ (inr 𝐕) rewrite wk-val-id-β 𝐕 = wk-mval-id
eval-sum-wk (γ · 𝐕) (var here) =
  let
    IH : WkMVal (omval-to-mval γ (wk-val (proj₁ (proj₂ (eval-sum γ 𝐕))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ 𝐕))))))) (omval-to-mval γ 𝐕)
    IH = eval-sum-wk γ 𝐕
    goal₀ : WkMVal (omval-to-mval (γ · 𝐕) (wk-val (Wk.wk-wk (proj₁ (proj₂ (eval-sum γ 𝐕)))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ 𝐕)))))))
                   (omval-to-mval γ (wk-val (proj₁ (proj₂ (eval-sum γ 𝐕))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ 𝐕)))))))
    goal₀ = omval-wk-drop₁ 𝐕 (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ 𝐕))))) (proj₁ (proj₂ (eval-sum γ 𝐕))) γ
    goal : WkMVal (omval-to-mval (γ · 𝐕) (wk-val (proj₁ (proj₂ (eval-sum (γ · 𝐕) (var here)))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum (γ · 𝐕) (var here)))))))) (omval-to-mval γ 𝐕)
    goal = wk-mval-trans goal₀ IH
  in
  goal
eval-sum-wk (γ · 𝐕) (var (there i)) =
  let
    IH = eval-sum-wk γ (var i)
    goal₀ : WkMVal (omval-to-mval (γ · 𝐕) (wk-val (Wk.wk-wk (proj₁ (proj₂ (eval-sum γ (var i))))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i)))))))) (omval-to-mval γ (wk-val (proj₁ (proj₂ (eval-sum γ (var i)))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i))))))))
    goal₀ = omval-wk-drop₁ 𝐕 (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i)))))) (proj₁ (proj₂ (eval-sum γ (var i)))) γ
    goal : WkMVal (omval-to-mval (γ · 𝐕) (wk-val (Wk.wk-wk (proj₁ (proj₂ (eval-sum γ (var i))))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i)))))))) (omval-to-mval γ (var i))
    goal = wk-mval-trans goal₀ IH
  in
  goal
eval-sum-wk (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)) =
  let
    IH = eval-sum-wk γ (var i)
    goal₀ : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (wk-val (Wk.wk-wk (proj₁ (proj₂ (eval-sum γ (var i))))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i)))))))) (omval-to-mval γ (wk-val (proj₁ (proj₂ (eval-sum γ (var i)))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i))))))))
    goal₀ = omval-wk-drop₂ M p K (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i)))))) (proj₁ (proj₂ (eval-sum γ (var i)))) γ
    goal : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (wk-val (Wk.wk-wk (proj₁ (proj₂ (eval-sum γ (var i))))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i)))))))) (omval-to-mval γ (var i))
    goal = wk-mval-trans goal₀ IH
  in
  goal

case-wkc : (γ : GCM.MEnv Γ) → (V : Γ ⊢ᵛ (X `+ Y)) → (M : (Γ ∙ X) ⊢ᶜ Z) → (N : (Γ ∙ Y) ⊢ᶜ Z) → {π : Γ ⊇ Δ} → (p : WkExt π) → (K : GCM.CStack Δ Z)
           → WkCState (gcmcstate-to-mcstate (GCM.eval-case γ V M N p K)) (M.eval-case V M N (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ p K))
case-wkc γ V M N p K =
  let
    e = eval-sum γ (GCM.eval γ V)
    π = proj₁ (proj₂ e)
    W = wk-val π (proj₁ (proj₂ (proj₂ (proj₂ e))))
    wt = wk-val-term π (proj₂ (proj₂ (proj₂ (proj₂ e))))

    g : WkMVal (omval-to-mval γ (wk-val (proj₁ (proj₂ (eval-sum γ (GCM.eval γ V)))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (GCM.eval γ V)))))))) (omval-to-mval γ (GCM.eval γ V))
    g = eval-sum-wk γ (GCM.eval γ V)

    f : WkMVal (omval-to-mval γ (GCM.eval γ V)) (M.eval V (gcmenv-to-menv γ WkExt.wkext-id))
    f = eval-wk γ V

    h : WkMVal (omval-to-mval γ (wk-val (proj₁ (proj₂ (eval-sum γ (GCM.eval γ V)))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (GCM.eval γ V)))))))) (M.eval V (gcmenv-to-menv γ WkExt.wkext-id))
    h = wk-mval-trans g f

    goal₀ : WkCState (M.eval-case₀ (omval-to-mval γ (wk-val (proj₁ (proj₂ (eval-sum γ (GCM.eval γ V)))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (GCM.eval γ V)))))))) M N (gcmenv-to-menv γ WkExt.wkext-id) (gcmcstack-to-mcstack γ p K))
                     (M.eval-case₀ (M.eval V (gcmenv-to-menv γ WkExt.wkext-id)) M N (gcmenv-to-menv γ WkExt.wkext-id) (gcmcstack-to-mcstack γ p K))
    goal₀ = eval-case₀-wk h M N (gcmenv-to-menv γ WkExt.wkext-id) (gcmcstack-to-mcstack γ p K)

    goal₁ : (M.eval-case₀ (omval-to-mval γ W) M N (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ p K)) ≡ (gcmcstate-to-mcstate (GCM.eval-case₀ γ W wt M N p K))
    goal₁ = case-wkc₀ γ W wt M N p K
    goal : WkCState (gcmcstate-to-mcstate (GCM.eval-case₀ γ W wt M N p K)) (M.eval-case V M N (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ p K))
    goal = subst (λ x → WkCState x (M.eval-case V M N (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ p K))) goal₁ goal₀
  in
  goal


--------------------------------------------------------------------------

gcmstep-to-mstep : {σ σ₁ : GCM.CState} → (σ →ᴳ σ₁) → Σ[ σᴹ ∈ M.CState ] (((gcmcstate-to-mcstate σ) →ᴹ σᴹ) × σᴹ ≈ᴹ (gcmcstate-to-mcstate σ₁))

gcmstep-to-mstep (eval→ {W = W} {γ = γ} {π = π} {p = p} {K = K}) = _ , eval→ , ≈ᴹ-bc (≈-wk₁ (wk-cstate-result (eval-gc-wk γ W p) (wk-cstack γ p W K)))
gcmstep-to-mstep (return→ {𝐖 = 𝐖} {M = M} {γ = γ} {Ψ = Ψ} {K = K} {π = π} {p = p} {π₁ = π₁} {p₁ = p₁}) =
  let
    eqv₀ : ⟨ M ╎ gcmenv-to-menv γ p · omval-to-mval γ 𝐖 ╎ gcmcstack-to-mcstack γ (wkext-trans p p₁) K ⟩ ≈ᴹ ⟨ wk-comp (wk-cong π) M ╎ gcmenv-to-menv γ {π = wk-id} wkext-id · omval-to-mval γ 𝐖 ╎ gcmcstack-to-mcstack γ (wkext-trans p p₁) K ⟩
    eqv₀ = ≈ᴹ-bc (≈-wk₁ (wk-cstate-comp (wk-cong π) refl (wk-menv-cong wk-mval-id (wkmenv-id-eq γ p)) wk-cstack-id))

    eqv : ⟨ M ╎ gcmenv-to-menv γ p · omval-to-mval γ 𝐖 ╎ gcmcstack-to-mcstack γ (wkext-trans p p₁) K ⟩ ≈ᴹ ⟨ wk-comp (wk-cong π) M ╎ gcmenv-to-menv γ {π = wk-id} wkext-id · omval-to-mval γ 𝐖 ╎ gcmcstack-to-mcstack (γ · 𝐖) (wkext-wk (wkext-trans p p₁)) K ⟩
    eqv = subst (λ x → ⟨ M ╎ gcmenv-to-menv γ p · omval-to-mval γ 𝐖 ╎ gcmcstack-to-mcstack γ (wkext-trans p p₁) K ⟩ ≈ᴹ ⟨ wk-comp (wk-cong π) M ╎ gcmenv-to-menv γ {π = wk-id} wkext-id · omval-to-mval γ 𝐖 ╎ x ⟩) (gcmcstack-wk-eq₁ γ 𝐖 (wkext-trans p p₁) K) eqv₀
  in
  _ , return→ , eqv
gcmstep-to-mstep (push→ {M = M} {N = N} {γ = γ} {π = π} {p = p} {K = K}) = _ , push→ , ≈ᴹ-refl
gcmstep-to-mstep (inc→ {M = M} {N = N} {γ = γ} {π = π} {p = p} {K = K}) =
  let
    eqv₀ : ⟨ M ╎ gcmenv-to-menv γ {π = wk-id} wkext-id · jumpᵛ N (gcmenv-to-menv γ {π = wk-id} wkext-id) (gcmcstack-to-mcstack γ p K) ╎ gcmcstack-to-mcstack γ p K ⟩ ≈ᴹ ⟨ M ╎ gcmenv-to-menv γ {π = wk-id} wkext-id · jumpᵛ N (gcmenv-to-menv γ {π = wk-id} wkext-id) (gcmcstack-to-mcstack γ p K) ╎ gcmcstack-to-mcstack γ p K ⟩
    eqv₀ = ≈ᴹ-refl

    eqv : ⟨ M ╎ gcmenv-to-menv γ {π = wk-id} wkext-id · jumpᵛ N (gcmenv-to-menv γ {π = wk-id} wkext-id) (gcmcstack-to-mcstack γ p K) ╎ gcmcstack-to-mcstack γ p K ⟩ ≈ᴹ ⟨ M ╎ gcmenv-to-menv γ {π = wk-id} wkext-id · jumpᵛ N (gcmenv-to-menv γ {π = wk-id} wkext-id) (gcmcstack-to-mcstack γ p K) ╎ gcmcstack-to-mcstack (γ ·﹝ N ╎ p ╎ K ﹞) (wkext-wk p) K ⟩
    eqv = subst (λ x → ⟨ M ╎ gcmenv-to-menv γ wkext-id · jumpᵛ N (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ p K) ╎ gcmcstack-to-mcstack γ p K ⟩ ≈ᴹ ⟨ M ╎ gcmenv-to-menv γ wkext-id · jumpᵛ N (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ p K) ╎ x ⟩) (gcmcstack-wk-eq γ N p K p K) eqv₀
  in
  _ , inc→ , eqv
gcmstep-to-mstep (rec→ {V = V} {W = W} {γ = γ} {π = π} {p = p} {K = K}) =
  let
    wk : WkCState (jump-to-state (M.eval V (gcmenv-to-menv γ {π = wk-id} WkExt.wkext-id)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id))) (gcmcstate-to-mcstate (GCM.eval-jump V W γ))
    wk = eval-jump-wk V W γ
    eqv : M.eval-jump V W (gcmenv-to-menv γ wkext-id) ≈ᴹ gcmcstate-to-mcstate (GCM.eval-jump V W γ)
    eqv = ≈ᴹ-bc (≈-wk₂ wk)
  in
  _ , rec→ , eqv
gcmstep-to-mstep (case→ {V = V} {γ = γ} {M = M} {N = N} {π = π} {p = p} {K = K}) =
  let
    eqv : M.eval-case V M N (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ p K) ≈ᴹ gcmcstate-to-mcstate (GCM.eval-case γ V M N p K)
    eqv = ≈ᴹ-bc (≈-wk₁ (case-wkc γ V M N p K))
  in
  _ , case→ , eqv
gcmstep-to-mstep (pmᶜ→ {W = W} {γ = γ} {M = M} {π = π} {p = p} {K = K}) =
  let
    wkcs : WkCStack (gcmcstack-to-mcstack (γ · GCM.proj₁-val γ (GCM.eval γ W) · wk-val (Wk.wk-wk wk-id) (GCM.proj₂-val γ (GCM.eval γ W))) (WkExt.wkext-wk (WkExt.wkext-wk p)) K) (gcmcstack-to-mcstack γ p K)
    wkcs = subst (λ x → WkCStack x (gcmcstack-to-mcstack γ p K)) (sym (gcstackeq (menv-wk-omval (menv-wk-omval (menv-id γ) (GCM.proj₁-val γ (GCM.eval γ W))) (wk-val (Wk.wk-wk wk-id) (GCM.proj₂-val γ (GCM.eval γ W)))) (WkExt.wkext-wk (WkExt.wkext-wk p)) p K)) wk-cstack-id
    eqv : ⟨ M ╎ gcmenv-to-menv γ wkext-id · M.eval₁ W (gcmenv-to-menv γ wkext-id) · M.eval₂ W (gcmenv-to-menv γ wkext-id) ╎ gcmcstack-to-mcstack γ p K ⟩ ≈ᴹ
          ⟨ M ╎ gcmenv-to-menv γ wkext-id · omval-to-mval γ (GCM.eval₁ W γ) · omval-to-mval (γ · GCM.eval₁ W γ) (wk-val (wk-wk wk-id) (GCM.eval₂ W γ)) ╎
                  gcmcstack-to-mcstack (γ · GCM.eval₁ W γ · wk-val (wk-wk wk-id) (GCM.eval₂ W γ)) (WkExt.wkext-wk (WkExt.wkext-wk p)) K ⟩
    eqv = ≈ᴹ-bc (≈-wk₁ (wk-cstate-comp wk-id (sym (wk-comp-id-β M)) (wk-menv-cong (eval₂-wk γ W) (wk-menv-cong (eval₁-wk γ W) wk-menv-id)) wkcs))
  in
  _ , pmᶜ→ , eqv
gcmstep-to-mstep (app→ {V = V} {W = W} {γ = γ} {π = π} {p = p} {K = K}) =
  let
    squashed = (squash-env (EvalGC.split (eval-gc γ p V)) (EvalGC.split (eval-gc γ p W)))

    π₁  = MEnvExtSplit.π-part₂ (MEnvDiamondSplit.lhs-split squashed)
    p₂  = MEnvExtSplit.p-part₂ (MEnvDiamondSplit.mid-split squashed)
    π₃  = MEnvExtSplit.π-part₂ (MEnvDiamondSplit.rhs-split squashed)
    gc₁ = gc γ p₂
    mv₁ = wk-val π₃ (EvalGC.result (eval-gc γ p W))

    M₁ = wk-comp (Wk.wk-cong π₁) (lam-to-comp (EvalGC.ψ-gc (eval-gc γ p V)) (EvalGC.result (eval-gc γ p V)))
    M₂ = (proj₁ (proj₂ (clo-to-comp (M.eval V (gcmenv-to-menv γ WkExt.wkext-id)))))
    γ₁ = gcmenv-to-menv (proj₁ gc₁) WkExt.wkext-id                                        · omval-to-mval (proj₁ gc₁) mv₁
    γ₂ = proj₂ (proj₂ (clo-to-comp (M.eval V (gcmenv-to-menv γ WkExt.wkext-id)))) · M.eval W (gcmenv-to-menv γ WkExt.wkext-id)

    p₁ = ((MEnvExtSplit.p-part₁ (MEnvDiamondSplit.mid-split (squash-env (EvalGC.split (eval-gc γ p V)) (EvalGC.split (eval-gc γ p W))))))
    K₀ = gcmcstack-to-mcstack (proj₁ gc₁) p₁ K
    K₁ = gcmcstack-to-mcstack (proj₁ gc₁ · mv₁) (WkExt.wkext-wk p₁) K
    K₂ = gcmcstack-to-mcstack γ p K

    cg = clo-gc γ V p

    ρ₀ : EvalGC.Ψ-gc (eval-gc γ p V) ⊇ proj₁ (clo-to-comp (M.eval V (gcmenv-to-menv γ {π = wk-id} wkext-id)))
    ρ₀ = proj₁ cg

    eq₀ : lam-to-comp (EvalGC.ψ-gc (eval-gc γ p V)) (EvalGC.result (eval-gc γ p V)) ≡ wk-comp (wk-cong ρ₀) M₂
    eq₀ = proj₁ (proj₂ cg)
    eq₁ : M₁ ≡ wk-comp (wk-cong π₁) (wk-comp (wk-cong ρ₀) M₂)
    eq₁ = cong (wk-comp (wk-cong π₁)) eq₀
    eq : M₁ ≡ wk-comp (wk-cong (wk-trans π₁ ρ₀)) M₂
    eq = trans eq₁ (wk-comp-id-β (wk-comp (wk-cong (wk-trans π₁ ρ₀)) M₂))

    mx₀ : WkMEnv ρ₀ (gcmenv-to-menv (EvalGC.ψ-gc (eval-gc γ p V)) wkext-id) (proj₂ (proj₂ (clo-to-comp (M.eval V (gcmenv-to-menv γ wkext-id)))))
    mx₀ = proj₂ (proj₂ cg)

    mx₁₀ : MEnvExt (MEnvExtSplit.π-part₂ (MEnvDiamondSplit.mid-split squashed)) γ (MEnvDiamondSplit.ψ-merge squashed)
    mx₁₀ = (MEnvExtSplit.m-part₂ (MEnvDiamondSplit.mid-split squashed))

    mx₁₁ : MEnvExt π₁ (MEnvDiamondSplit.ψ-merge squashed) (EvalGC.ψ-gc (eval-gc γ p V))
    mx₁₁ = MEnvExtSplit.m-part₂ (MEnvDiamondSplit.lhs-split (squash-env (EvalGC.split (eval-gc γ p V)) (EvalGC.split (eval-gc γ p W))))

    mge = merge-gc-eq squashed

    mx₁₂ : MEnvExt π₁ (proj₁ (gc γ (MEnvExtSplit.p-part₂ (MEnvDiamondSplit.mid-split squashed)))) (EvalGC.ψ-gc (eval-gc γ p V))
    mx₁₂ = subst (λ x → MEnvExt π₁ x (EvalGC.ψ-gc (eval-gc γ p V))) mge mx₁₁

    mx₁ : WkMEnv π₁ (gcmenv-to-menv (proj₁ gc₁) WkExt.wkext-id) (gcmenv-to-menv (EvalGC.ψ-gc (eval-gc γ p V)) {π = wk-id} wkext-id)
    mx₁ = menvext-to-wkmenv mx₁₂

    wkm₀ : WkMVal (omval-to-mval (EvalGC.ψ-gc (eval-gc γ p W)) (EvalGC.result (eval-gc γ p W))) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id))
    wkm₀ = eval-gc-wk γ W p

    mx₂₁ : MEnvExt π₃ (MEnvDiamondSplit.ψ-merge squashed) (EvalGC.ψ-gc (eval-gc γ p W))
    mx₂₁ = MEnvExtSplit.m-part₂ (MEnvDiamondSplit.rhs-split squashed)

    mx₂ : MEnvExt π₃ (proj₁ (gc γ p₂)) (EvalGC.ψ-gc (eval-gc γ p W))
    mx₂ = subst (λ x → MEnvExt π₃ x (EvalGC.ψ-gc (eval-gc γ p W))) mge mx₂₁

    wkm₁₁ : WkMVal (omval-to-mval (proj₁ (gc γ (MEnvExtSplit.p-part₂ (MEnvDiamondSplit.mid-split squashed)))) (wk-val π₃ (EvalGC.result (eval-gc γ p W)))) (omval-to-mval (EvalGC.ψ-gc (eval-gc γ p W)) (EvalGC.result (eval-gc γ p W)))
    wkm₁₁ = omval-wk (EvalGC.result (eval-gc γ p W)) mx₂

    wkm₁ : WkMVal (omval-to-mval (proj₁ gc₁) (wk-val π₃ (EvalGC.result (eval-gc γ p W)))) (omval-to-mval (EvalGC.ψ-gc (eval-gc γ p W)) (EvalGC.result (eval-gc γ p W)))
    wkm₁ = wkm₁₁

    wkm : WkMVal (omval-to-mval (proj₁ gc₁) (wk-val π₃ (EvalGC.result (eval-gc γ p W)))) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id))
    wkm = wk-mval-trans wkm₁ wkm₀

    mx : WkMEnv (wk-cong (wk-trans π₁ ρ₀)) γ₁ γ₂
    mx = wk-menv-cong wkm (wk-MEnvᴹ-trans mx₁ mx₀)

    ρ : (MEnvDiamondSplit.Ψ-merge (squash-env (EvalGC.split (eval-gc γ p V)) (EvalGC.split (eval-gc γ p W))) ∙ X) ⊇ (proj₁ (clo-to-comp (M.eval V (gcmenv-to-menv γ {π = wk-id} wkext-id))) ∙ X)
    ρ = wk-cong (wk-trans π₁ ρ₀)

    cseq₁ : K₁ ≡ K₀
    cseq₁ = gcstackeq (menv-wk-omval (menv-id (proj₁ gc₁)) mv₁) (wkext-wk p₁) p₁ K
    cseq₂ : K₂ ≡ K₀
    cseq₂ = gcstackeq (proj₂ gc₁) p p₁ K

    wk₁ : WkCState ⟨ M₁ ╎ γ₁ ╎ K₁ ⟩ ⟨ M₂ ╎ γ₂ ╎ K₂ ⟩
    wk₁ = wk-cstate-comp ρ eq mx (subst (λ x → WkCStack x K₂) (trans cseq₂ (sym cseq₁)) wk-cstack-id)

    eqv = ≈ᴹ-bc (≈-wk₁ wk₁)
  in
  _ , app→ , eqv


gcmstep-to-mstep-eqv : {σ σ₁ : GCM.CState} {σᴹ : M.CState} → (σ →ᴳ σ₁) → ((gcmcstate-to-mcstate σ) →ᴹ σᴹ) → σᴹ ≈ᴹ (gcmcstate-to-mcstate σ₁)
gcmstep-to-mstep-eqv {σ₁ = σ₁} {σᴹ = σᴹ} σ→ᵀᴹσ₁ mσ→ᴹσᴹ =
  let
    t = gcmstep-to-mstep σ→ᵀᴹσ₁
    t₁ = proj₂ (proj₂ t)
    goal : σᴹ ≈ᴹ gcmcstate-to-mcstate σ₁
    goal = subst (λ x → x ≈ᴹ gcmcstate-to-mcstate σ₁) (M.determinismꟲ′ (proj₁ (proj₂ t)) mσ→ᴹσᴹ) t₁
  in
  goal
