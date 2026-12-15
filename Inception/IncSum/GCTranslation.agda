{-# OPTIONS --no-postfix-projections #-}

open import Inception.IncSum.Data
import Inception.IncSum.Syntax as Syntax using (Ty)
module Inception.IncSum.GCTranslation (𝒜 : Alg) (ℛ : Syntax.Ty 𝒜) where

open import Inception.IncSum.Syntax 𝒜
open import Inception.Prelude
open import Inception.Rewriting

open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; subst₂; cong; cong₂; sym; dcong₂; trans)

open import Inception.IncSum.GCMachine 𝒜 ℛ as GCM renaming (_→ᶜ_ to _→ᴳ_)
open import Inception.IncSum.Machine 𝒜 ℛ as M renaming (_→ᶜ_ to _→ᴹ_)

open import Inception.IncSum.GCMachineProps 𝒜 ℛ as GCMProps
open import Inception.IncSum.MachineProps 𝒜 ℛ as MProps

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

  omval-to-mval : GCM.MEnv Γ → GCM.OMVal Γ X → M.MVal X
  omval-to-mval γ unit = unitᵛ
  omval-to-mval γ (dat D) = datᵛ D
  omval-to-mval γ (pair 𝐕 𝐖) = pairᵛ (omval-to-mval γ 𝐕) (omval-to-mval γ 𝐖)
  omval-to-mval γ (inl 𝐕) = inlᵛ (omval-to-mval γ 𝐕)
  omval-to-mval γ (inr 𝐕) = inrᵛ (omval-to-mval γ 𝐕)
  omval-to-mval γ (lam M) = cloᵛ M (gcmenv-to-menv γ {π = wk-id} wkext-id)
  omval-to-mval ⋄ (var ())
  omval-to-mval (γ · 𝐖) (var here) = omval-to-mval γ 𝐖
  omval-to-mval (γ · 𝐖) (var (there i)) = omval-to-mval γ (var i)
  omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (var here) = jumpᵛ M (gcmenv-to-menv γ {π = wk-id} wkext-id) (gcmcstack-to-mcstack γ p K)
  omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)) = omval-to-mval γ (var i)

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

omval-dat : (γ : GCM.MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → (D : 𝒟) → (omval-to-mval (ψ-gc (eval-gc γ p (dat D))) (result (eval-gc γ p (dat D)))) ≡ (datᵛ D)
omval-dat ⋄ wkext-id D = refl
omval-dat (γ · x) wkext-id D = refl
omval-dat (γ · x) (wkext-wk p) D = refl
omval-dat (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) wkext-id D = refl
omval-dat (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (wkext-wk p) D = refl


lookup-arg-next-eq : (γ : GCM.MEnv Γ) → (i : Γ ∋ `𝓅) → (M.lookup-arg (gcmenv-to-menv γ {π = wk-id} wkext-id) i) ≡ (M.lookup-arg (gcmenv-to-menv (γ · var i) {π = wk-id} wkext-id) here)
lookup-arg-next-eq (γ · 𝐖) here = lookup-here-eq (gcmenv-to-menv γ wkext-id) (gcmenv-to-menv γ wkext-id · omval-to-mval γ 𝐖) (omval-to-mval γ 𝐖)
lookup-arg-next-eq (γ · 𝐖) (there i) =
  let
    IH : M.lookup-arg (gcmenv-to-menv γ wkext-id) i ≡ M.lookup-arg (gcmenv-to-menv γ wkext-id · omval-to-mval γ (var i))
     here
    IH = lookup-arg-next-eq γ i
    goal : M.lookup-arg (gcmenv-to-menv γ wkext-id) i ≡ M.lookup-arg (gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ 𝐖 · omval-to-mval γ (var i)) here
    goal = trans IH (lookup-here-eq (gcmenv-to-menv γ wkext-id) (gcmenv-to-menv γ wkext-id · omval-to-mval γ 𝐖) (omval-to-mval γ (var i)))
  in
  goal
lookup-arg-next-eq (γ ·﹝ M ╎ p ╎ K ﹞) (there i) =
  let
    IH = lookup-arg-next-eq γ i
    goal : M.lookup-arg (gcmenv-to-menv γ WkExt.wkext-id) i ≡ M.lookup-arg (gcmenv-to-menv γ WkExt.wkext-id · jumpᵛ M (gcmenv-to-menv γ WkExt.wkext-id) (gcmcstack-to-mcstack γ p K) · omval-to-mval γ (var i)) here
    goal = trans IH (lookup-here-eq (gcmenv-to-menv γ WkExt.wkext-id) (gcmenv-to-menv γ WkExt.wkext-id · jumpᵛ M (gcmenv-to-menv γ WkExt.wkext-id) (gcmcstack-to-mcstack γ p K)) (omval-to-mval γ (var i)))
  in
  goal


lookup-arg-comm : (γ : GCM.MEnv Γ) → (i : Γ ∋ `𝓅) → GCM.lookup-arg γ i ≡ M.lookup-arg (gcmenv-to-menv γ wkext-id) i
lookup-arg-comm ⋄ ()
lookup-arg-comm (γ · 𝐖) (there i) = lookup-arg-comm γ i
lookup-arg-comm (γ · var i) here =
  let
    IH : GCM.lookup-arg γ i ≡ M.lookup-arg (gcmenv-to-menv γ wkext-id) i
    IH = lookup-arg-comm γ i
    goal : GCM.lookup-arg γ i ≡ M.lookup-arg (gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i)) here
    goal = trans IH (lookup-arg-next-eq γ i)
  in
  goal
lookup-arg-comm (γ · dat D) here = refl
lookup-arg-comm (γ ·﹝ M ╎ p ╎ K ﹞) (there i) = lookup-arg-comm γ i


eval-args-comm : (γ : GCM.MEnv Γ) → {n : ℕ} → (a : Vec (Γ ⊢ᵛ `𝓅) n) → (GCM.eval-args a γ) ≡ (M.eval-args a (gcmenv-to-menv γ WkExt.wkext-id))
eval-args-comm ⋄ [] = refl
eval-args-comm ⋄ (Syntax.dat D ∷ a) = cong (D ∷_) (eval-args-comm ⋄ a)
eval-args-comm ⋄ (Syntax.op o args ∷ a) = cong₂ _∷_ (cong (apply o) (eval-args-comm ⋄ args)) (eval-args-comm ⋄ a)
eval-args-comm (γ · 𝐖) [] = eval-args-comm γ []
eval-args-comm (γ · 𝐖) (Syntax.var i ∷ a) = cong₂ _∷_ (lookup-arg-comm (γ · 𝐖) i) (eval-args-comm (γ · 𝐖) a)
eval-args-comm (γ · 𝐖) (Syntax.dat D ∷ a) = cong (D ∷_) (eval-args-comm (γ · 𝐖) a)
eval-args-comm (γ · 𝐖) (Syntax.op o args ∷ a) = cong₂ _∷_ (cong (apply o) (eval-args-comm (γ · 𝐖) args)) (eval-args-comm (γ · 𝐖) a)
eval-args-comm (γ ·﹝ M ╎ p ╎ K ﹞) [] = eval-args-comm γ []
eval-args-comm (γ ·﹝ M ╎ p ╎ K ﹞) (Syntax.var i ∷ a) = cong₂ _∷_ (lookup-arg-comm (γ ·﹝ M ╎ p ╎ K ﹞) i) (eval-args-comm (γ ·﹝ M ╎ p ╎ K ﹞) a)
eval-args-comm (γ ·﹝ M ╎ p ╎ K ﹞) (Syntax.dat D ∷ a) = cong (D ∷_) (eval-args-comm (γ ·﹝ M ╎ p ╎ K ﹞) a)
eval-args-comm (γ ·﹝ M ╎ p ╎ K ﹞) (Syntax.op o args ∷ a) = cong₂ _∷_ (cong (apply o) (eval-args-comm (γ ·﹝ M ╎ p ╎ K ﹞) args)) (eval-args-comm (γ ·﹝ M ╎ p ╎ K ﹞) a)

omval-op : (γ : GCM.MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → (o : 𝒪) → (a : Vec (Γ ⊢ᵛ `𝓅) ∣ o ∣) → (omval-to-mval (ψ-gc (eval-gc γ p (op o a))) (result (eval-gc γ p (op o a)))) ≡ (datᵛ (Alg.apply 𝒜 o (GCM.eval-args a γ)))
omval-op ⋄ wkext-id o a = refl
omval-op (γ · x) wkext-id o a = refl
omval-op (γ · x) (wkext-wk p) o a = refl
omval-op (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) wkext-id o a = refl
omval-op (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (wkext-wk p) o a = refl

omval-unit : (γ : GCM.MEnv Γ) → (W : GCM.OMVal Γ `𝟙) → omval-to-mval γ W ≡ unitᵛ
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

omval-wk-drop₁ : (𝐕 : GCM.OMVal Γ Y) → (𝐖 : GCM.OMVal Δ X) → (π : Γ ⊇ Δ) → (γ : GCM.MEnv Γ)
                → WkMVal (omval-to-mval (γ · 𝐕) (wk-omval (Wk.wk-wk π) 𝐖)) (omval-to-mval γ (wk-omval π 𝐖))
omval-wk-drop₁ 𝐕 unit π γ = wk-unitᵛ
omval-wk-drop₁ 𝐕 (pair 𝐖₁ 𝐖₂) π γ = wk-pairᵛ (omval-wk-drop₁ 𝐕 𝐖₁ π γ) (omval-wk-drop₁ 𝐕 𝐖₂ π γ)
omval-wk-drop₁ 𝐕 (inl 𝐖) π γ = wk-inlᵛ (omval-wk-drop₁ 𝐕 𝐖 π γ)
omval-wk-drop₁ 𝐕 (inr 𝐖) π γ = wk-inrᵛ (omval-wk-drop₁ 𝐕 𝐖 π γ)
omval-wk-drop₁ 𝐕 (lam M) π γ = wk-cloᵛ (wk-wk wk-id) (wk-comp-id-β (wk-comp (wk-cong (Wk.wk-wk π)) M)) (wk-menv-wk (omval-to-mval γ 𝐕) wk-menv-id)
omval-wk-drop₁ 𝐕 (var i) π γ = wk-mval-id
omval-wk-drop₁ 𝐕 (dat D) π γ = wk-mval-id

omval-wk-drop₂ : (M : (Γ ∙ `𝓅) ⊢ᶜ Y) → {ρ : Γ ⊇ Ψ} → (r : WkExt ρ) → (K : GCM.CStack Ψ Y) → (𝐖 : GCM.OMVal Δ X) → (π : Γ ⊇ Δ) → (γ : GCM.MEnv Γ)
                → WkMVal (omval-to-mval (γ ·﹝ M ╎ r ╎ K ﹞) (wk-omval (Wk.wk-wk π) 𝐖)) (omval-to-mval γ (wk-omval π 𝐖))
omval-wk-drop₂ M r K unit π γ = wk-unitᵛ
omval-wk-drop₂ M r K (dat D) π γ = wk-datᵛ
omval-wk-drop₂ M r K (pair 𝐕 𝐖) π γ = wk-pairᵛ (omval-wk-drop₂ M r K 𝐕 π γ) (omval-wk-drop₂ M r K 𝐖 π γ)
omval-wk-drop₂ M r K (inl 𝐕) π γ = wk-inlᵛ (omval-wk-drop₂ M r K 𝐕 π γ)
omval-wk-drop₂ M r K (inr 𝐕) π γ = wk-inrᵛ (omval-wk-drop₂ M r K 𝐕 π γ)
omval-wk-drop₂ M r K (lam N) π γ = wk-cloᵛ (Wk.wk-wk wk-id) refl (wk-menv-wk (jumpᵛ M (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ r K)) wk-menv-id)
omval-wk-drop₂ M r K (var i) π γ = wk-mval-id

omval-wk : (𝐖 : GCM.OMVal Δ X) → {π : Γ ⊇ Δ} → {γ : GCM.MEnv Γ} → {δ : GCM.MEnv Δ} → MEnvExt π γ δ
           → WkMVal (omval-to-mval γ (wk-omval π 𝐖)) (omval-to-mval δ 𝐖)
omval-wk 𝐖 (menv-id γ) rewrite wk-omval-id-β {𝐖 = 𝐖} = wk-mval-id
omval-wk 𝐖 {π = (wk-wk π)} {γ = γ · _} {δ = δ} (menv-wk-omval mx 𝐕) = wk-mval-trans (omval-wk-drop₁ 𝐕 𝐖 π γ) (omval-wk 𝐖 mx)
omval-wk 𝐖 {π = (wk-wk π)} {γ = γ ·﹝ M ╎ r ╎ K ﹞} {δ = δ} (menv-wk-jump mx M r K) = wk-mval-trans (omval-wk-drop₂ M r K 𝐖 π γ) (omval-wk 𝐖 mx)


lookup-next-eq : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → (M.lookup i (gcmenv-to-menv γ {π = wk-id} wkext-id)) ≡ (M.lookup here (gcmenv-to-menv (γ · var i) {π = wk-id} wkext-id))
lookup-next-eq ⋄ ()
lookup-next-eq (γ · x) here = refl
lookup-next-eq (γ · x) (there i) = lookup-next-eq γ i
lookup-next-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here = refl
lookup-next-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) = lookup-next-eq γ i


lookup-omval-eq : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → (𝐖 : OMVal Γ Y) →
                    (omval-to-mval (γ · 𝐖) (wk-omval (lookup-ctx-wk γ i 𝐖) (result (lookup-gc γ wkext-id i))))
                  ≡ (omval-to-mval (ψ-gc (lookup-gc (γ · 𝐖) wkext-id (there i))) (result (lookup-gc (γ · 𝐖) wkext-id (there i))))
lookup-omval-eq ⋄ () 𝐖
lookup-omval-eq (γ · x) here 𝐖 = refl
lookup-omval-eq (γ · x) (there i) 𝐖 = refl
lookup-omval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here 𝐖 = refl
lookup-omval-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) 𝐖 = refl

lookup-omval-label-eq : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → (M : (Γ ∙ `𝓅) ⊢ᶜ Y) → {ρ : Γ ⊇ Δ} → (r : WkExt ρ) → (K : GCM.CStack Δ Y) →
                      (omval-to-mval (γ ·﹝ M ╎ r ╎ K ﹞) (wk-omval (lookup-ctx-label-wk γ i M r K) (result (lookup-gc γ wkext-id i))))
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
    goal : WkMVal (omval-to-mval (γ · 𝐖) (wk-omval (Wk.wk-wk wk-id) 𝐖)) (omval-to-mval γ 𝐖)
    goal = omval-wk 𝐖 (menv-wk-omval (menv-id γ) 𝐖)
  in
  goal
lookup-gc-wk (γ · unit) here (wkext-wk p) = wk-unitᵛ
lookup-gc-wk (γ · (dat D)) here (wkext-wk p) = wk-datᵛ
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

    c : WkMVal (omval-to-mval (γ · 𝐖) (wk-omval (lookup-ctx-wk γ i 𝐖) (result (lookup-gc γ wkext-id i)))) (omval-to-mval (ψ-gc (lookup-gc γ wkext-id i)) (result (lookup-gc γ wkext-id i)))
    c = omval-wk (result (lookup-gc γ wkext-id i)) (lookup-gc-menvext γ i 𝐖)

    d : WkMVal (omval-to-mval (ψ-gc (lookup-gc (γ · 𝐖) {π = wk-cong π} wkext-id (there i))) (result (lookup-gc (γ · 𝐖) {π = wk-cong π} wkext-id (there i))))      (omval-to-mval (ψ-gc (lookup-gc γ {π = π} wkext-id i)) (result (lookup-gc γ wkext-id i)))
    d = subst (λ x → WkMVal x (omval-to-mval (ψ-gc (lookup-gc γ {π = π} wkext-id i)) (result (lookup-gc γ wkext-id i)))) (lookup-omval-eq γ i 𝐖) c

    goal : WkMVal (omval-to-mval (ψ-gc (lookup-gc (γ · 𝐖) {π = wk-cong π} wkext-id (there i))) (result (lookup-gc (γ · 𝐖) {π = wk-cong π} wkext-id (there i)))) (M.lookup (there i) (gcmenv-to-menv γ wkext-id · omval-to-mval γ 𝐖))
    goal = wk-mval-trans d IH
  in
  goal

lookup-gc-wk (γ · unit) (there i) (wkext-wk p) = lookup-gc-wk γ i p
lookup-gc-wk (γ · (dat D)) (there i) (wkext-wk p) = lookup-gc-wk γ i p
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

    c : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (wk-omval (lookup-ctx-label-wk γ i M p K) (result (lookup-gc γ wkext-id i)))) (omval-to-mval (ψ-gc (lookup-gc γ wkext-id i)) (result (lookup-gc γ wkext-id i)))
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
eval-gc-wk γ (dat D) p rewrite omval-dat γ p D = wk-datᵛ
eval-gc-wk γ (op o a) p rewrite omval-op γ p o a | eval-args-comm γ a = wk-datᵛ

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

gcmcstack-wk-eq₁ : (γ : GCM.MEnv Γ) → (𝐖 : GCM.OMVal Γ Y) → {π : Γ ⊇ Δ} → (p : WkExt π) → (K : GCM.CStack Δ X)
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

omval-str-dat-eq₀ : (γ : GCM.MEnv Γ) → (𝐕 : OMVal Γ X) → (i : (Γ ∙ X) ∋ `𝓅) → omval-to-mval γ (str-dat (var i) (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕)) ≡ omval-to-mval (γ · 𝐕) (var i)
omval-str-dat-eq₀ ⋄ (dat N) here = refl
omval-str-dat-eq₀ (γ · 𝐖) 𝐕 here =
  let
    goal : omval-to-mval (γ · 𝐖) (str-dat 𝐕 (WkExt.wkext-id) (γ · 𝐖)) ≡ omval-to-mval (γ · 𝐖) 𝐕
    goal = subst (λ x → omval-to-mval (γ · 𝐖) x ≡ omval-to-mval (γ · 𝐖) 𝐕) (sym (str-dat-id (γ · 𝐖) 𝐕)) refl
  in
  goal
omval-str-dat-eq₀ (γ · 𝐖) 𝐕 (there i) = subst (λ x → omval-to-mval (γ · 𝐖) x ≡ omval-to-mval (γ · 𝐖) (var i)) (sym (str-dat-id (γ · 𝐖) (var i))) refl
omval-str-dat-eq₀ (γ ·﹝ M ╎ p ╎ K ﹞) 𝐕 here = subst (λ x → omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) x ≡ omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) 𝐕) (sym (str-dat-id (γ ·﹝ M ╎ p ╎ K ﹞) 𝐕)) refl
omval-str-dat-eq₀ (γ ·﹝ M ╎ p ╎ K ﹞) 𝐕 (there i) = subst (λ x → omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) x ≡ omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (var i)) (sym (str-dat-id (γ ·﹝ M ╎ p ╎ K ﹞) (var i))) refl

omval-str-dat-eq : (γ : GCM.MEnv Γ) → (𝐕 : OMVal Γ X) → (𝐖 : OMVal (Γ ∙ X) `𝓅) → omval-to-mval γ (str-dat 𝐖 (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕)) ≡ omval-to-mval (γ · 𝐕) 𝐖
omval-str-dat-eq γ 𝐕 (var i) = omval-str-dat-eq₀ γ 𝐕 i
omval-str-dat-eq γ 𝐕 (dat N) = refl

lookup-omval-comm : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → (M.lookup i (gcmenv-to-menv γ wkext-id)) ≡ (omval-to-mval γ (var i))
lookup-omval-comm ⋄ ()
lookup-omval-comm (γ · x) here = refl
lookup-omval-comm (γ · x) (there i) = lookup-omval-comm γ i
lookup-omval-comm (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here = refl
lookup-omval-comm (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) = lookup-omval-comm γ i


lookup-label-v : (i : Γ ∋ `ℓ) → (𝐖 : OMVal Γ `𝓅) → (γ : GCM.MEnv Γ) → (jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval γ 𝐖)) ≡ (gcmcstate-to-mcstate (lookup-label i 𝐖 γ))
lookup-label-v here 𝐖 (γ · var i) =
  let
    IH = lookup-label-v i (str-dat 𝐖 (WkExt.wkext-wk WkExt.wkext-id) (γ · var i)) γ

    a : (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) ≡ (omval-to-mval γ (var i))
    a  = lookup-omval-comm γ i

    b : omval-to-mval (γ · var i) 𝐖 ≡ omval-to-mval γ (str-dat 𝐖 (WkExt.wkext-wk WkExt.wkext-id) (γ · var i))
    b = sym (omval-str-dat-eq γ (var i) 𝐖)

    d : jump-to-state (omval-to-mval γ (var i)) (omval-to-mval (γ · var i) 𝐖) ≡ jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval γ (str-dat 𝐖 (WkExt.wkext-wk WkExt.wkext-id) (γ · var i)))
    d = subst₂ (λ x y → jump-to-state (omval-to-mval γ (var i)) (omval-to-mval (γ · var i) 𝐖) ≡ jump-to-state x y) (sym a) b refl

    goal : jump-to-state (omval-to-mval γ (var i)) (omval-to-mval (γ · var i) 𝐖) ≡ gcmcstate-to-mcstate (lookup-label i (str-dat 𝐖 (WkExt.wkext-wk WkExt.wkext-id) (γ · var i)) γ)
    goal = trans d IH
  in
  goal
lookup-label-v here (var (there i)) (γ ·﹝ M ╎ p ╎ K ﹞) =
  let
    b :      ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i) ╎ gcmcstack-to-mcstack γ p K ⟩
           ≡ ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i) ╎ gcmcstack-to-mcstack (γ · (var i)) (WkExt.wkext-wk p) K ⟩
    b = subst (λ x → ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i) ╎ gcmcstack-to-mcstack γ p K ⟩ ≡ ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i) ╎ x ⟩) (sym (gcstackeq (menv-wk-omval (menv-id γ) (var i)) (WkExt.wkext-wk p) p K)) refl

    goal :   ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i) ╎ gcmcstack-to-mcstack γ p K ⟩
           ≡ ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (str-dat (var i) WkExt.wkext-id γ) ╎ gcmcstack-to-mcstack (γ · str-dat (var i) WkExt.wkext-id γ) (WkExt.wkext-wk p) K ⟩
    goal = subst (λ x → ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ (var i) ╎ gcmcstack-to-mcstack γ p K ⟩ ≡ ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · omval-to-mval γ x ╎ gcmcstack-to-mcstack (γ · x) (WkExt.wkext-wk p) K ⟩) (sym (str-dat-id γ (var i))) b
  in
  goal
lookup-label-v here (dat N) (γ ·﹝ M ╎ p ╎ K ﹞) =
  let
    goal :   ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · (datᵛ N) ╎ gcmcstack-to-mcstack γ p K ⟩
           ≡ ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · (datᵛ N) ╎ gcmcstack-to-mcstack (γ · (dat N)) (WkExt.wkext-wk p) K ⟩
    goal = subst (λ x → ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · (datᵛ N) ╎ gcmcstack-to-mcstack γ p K ⟩ ≡ ⟨ M ╎ gcmenv-to-menv γ WkExt.wkext-id · (datᵛ N) ╎ x ⟩) (sym (gcstackeq (menv-wk-omval (menv-id γ) (dat N)) (WkExt.wkext-wk p) p K)) refl
  in
  goal
lookup-label-v (there i) (var i₂) (γ · 𝐕) =
  let
    IH :   jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval γ (str-dat (var i₂) (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕))) ≡ gcmcstate-to-mcstate (lookup-label i (str-dat (var i₂) (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕)) γ)
    IH = lookup-label-v i (str-dat (var i₂) (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕)) γ
    goal : jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval (γ · 𝐕) (var i₂)) ≡ gcmcstate-to-mcstate (lookup-label i (str-dat (var i₂) (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕)) γ)
    goal = subst (λ x → jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) x ≡ gcmcstate-to-mcstate (lookup-label i (str-dat (var i₂) (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕)) γ))
                 (omval-str-dat-eq₀ γ 𝐕 i₂) IH
  in
  goal
lookup-label-v (there i) (dat N) (γ · 𝐕) = lookup-label-v i (str-dat (dat N) (WkExt.wkext-wk WkExt.wkext-id) (γ · 𝐕)) γ
lookup-label-v (there i) (var (there i₁)) (γ ·﹝ M ╎ p ╎ K ﹞) =
  let
    IH = lookup-label-v i (str-dat (var (there i₁)) (WkExt.wkext-wk WkExt.wkext-id) (γ · (var i))) γ
    goal :  jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval γ (var i₁)) ≡ gcmcstate-to-mcstate (lookup-label i (str-dat (var i₁) WkExt.wkext-id γ) γ)
    goal = subst (λ x → jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (omval-to-mval γ x) ≡ gcmcstate-to-mcstate (lookup-label i (str-dat (var i₁) WkExt.wkext-id γ) γ))  ((str-dat-id γ (var i₁))) IH
  in
  goal
lookup-label-v (there i) (dat D) (γ ·﹝ M ╎ p ╎ K ﹞) =
  lookup-label-v i (str-dat (dat D) (WkExt.wkext-wk WkExt.wkext-id) (γ · (var i))) γ

omval-lookup-ext-eq : (γ : GCM.MEnv Γ) → (δ : GCM.MEnv Δ) → {π : Γ ⊇ Δ} → (MEnvExt π γ δ) → (𝐖 : GCM.OMVal Δ `𝓅) → omval-to-mval γ (wk-omval π 𝐖) ≡ omval-to-mval δ 𝐖
omval-lookup-ext-eq ⋄ ⋄ (menv-id γ) (dat N) = refl
omval-lookup-ext-eq ⋄ (δ · x) () 𝐖
omval-lookup-ext-eq ⋄ (δ ·﹝ x ╎ x₁ ╎ x₂ ﹞) () 𝐖
omval-lookup-ext-eq (γ · x) ⋄ (menv-wk-omval mx 𝐖) (dat N) = refl
omval-lookup-ext-eq (γ · x) (δ · _) (menv-id γ₁) (var i) = refl
omval-lookup-ext-eq (γ · x) (δ · _) (menv-id γ₁) (dat N) = refl
omval-lookup-ext-eq (γ · x) (δ · x₁) {π = wk-wk π} (menv-wk-omval mx 𝐖) (var i) = omval-lookup-ext-eq γ (δ · x₁) {π = π} mx (var i)
omval-lookup-ext-eq (γ · x) (δ · x₁) (menv-wk-omval mx 𝐖) (dat N) = refl
omval-lookup-ext-eq (γ · x) (δ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞) {π = wk-wk π} (menv-wk-omval mx 𝐖) (var i) = omval-lookup-ext-eq γ (δ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞) {π = π} mx (var i)
omval-lookup-ext-eq (γ · x) (δ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞) (menv-wk-omval mx 𝐖) (dat N) = refl
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) ⋄ (menv-wk-jump mx M r K) (dat N) = refl
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ · x₃) {π = wk-wk π} (menv-wk-jump mx M r K) (var i) = omval-lookup-ext-eq γ (δ · x₃) {π = π} mx (var i)
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ · x₃) (menv-wk-jump mx M r K) (dat N) = refl
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ ·﹝ _ ╎ _ ╎ _ ﹞) (menv-id γ₁) (var i) = refl
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ ·﹝ _ ╎ _ ╎ _ ﹞) (menv-id γ₁) (dat N) = refl
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ ·﹝ x₃ ╎ x₄ ╎ x₅ ﹞) {π = wk-wk π} (menv-wk-jump mx M r K) (var i) = omval-lookup-ext-eq γ (δ ·﹝ x₃ ╎ x₄ ╎ x₅ ﹞) {π = π} mx (var i)
omval-lookup-ext-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (δ ·﹝ x₃ ╎ x₄ ╎ x₅ ﹞) (menv-wk-jump mx M r K) (dat N) = refl


lookup-t-eq : (i : Γ ∋ `𝓅) → (γ : GCM.MEnv Γ) → omval-to-mval γ (GCM.lookup i γ) ≡ M.lookup i (gcmenv-to-menv γ wkext-id)
lookup-t-eq here (γ · var i) = refl
lookup-t-eq here (γ · dat N) = refl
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
omval-eval-eq (Syntax.dat D) γ = refl
omval-eval-eq (Syntax.op o args) γ rewrite eval-args-comm γ args = refl


lookup-label-wk : (i : Γ ∋ `ℓ) → (W : Γ ⊢ᵛ `𝓅) → (γ : GCM.MEnv Γ) → MProps.WkCState (jump-to-state (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id))) (gcmcstate-to-mcstate (lookup-label i (GCM.eval γ W) γ))

lookup-label-wk i W γ rewrite sym (lookup-label-v i (GCM.eval γ W) γ) | omval-eval-eq W γ = wk-cstate-id


eval-jump-wk : (V : Γ ⊢ᵛ `ℓ) → (W : Γ ⊢ᵛ `𝓅) → (γ : GCM.MEnv Γ) → MProps.WkCState (jump-to-state (M.eval V (gcmenv-to-menv γ WkExt.wkext-id)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id))) (gcmcstate-to-mcstate (GCM.eval-jump V W γ))
eval-jump-wk (var i) W γ = lookup-label-wk i W γ

--------------------------------------------------------------------------
---- lemmas for pmᶜ→ case

lookup-wk : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → WkMVal (omval-to-mval γ (GCM.lookup i γ)) (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id))
lookup-wk (γ · 𝐖) (there i) =
  let
    IH : WkMVal (omval-to-mval γ (GCM.lookup i γ)) (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id))
    IH = lookup-wk γ i
    a : WkMVal (omval-to-mval (γ · 𝐖) (wk-omval (Wk.wk-wk wk-id) (GCM.lookup i γ))) (omval-to-mval γ (wk-omval wk-id (GCM.lookup i γ)))
    a = omval-wk-drop₁ 𝐖 (GCM.lookup i γ) wk-id γ
    b : WkMVal (omval-to-mval (γ · 𝐖) (wk-omval (Wk.wk-wk wk-id) (GCM.lookup i γ))) (omval-to-mval γ (GCM.lookup i γ))
    b = subst (λ x → WkMVal (omval-to-mval (γ · 𝐖) (wk-omval (Wk.wk-wk wk-id) (GCM.lookup i γ))) (omval-to-mval γ x)) (wk-omval-id-β {𝐖 = GCM.lookup i γ}) a
    goal : WkMVal (omval-to-mval (γ · 𝐖) (wk-omval (Wk.wk-wk wk-id) (GCM.lookup i γ))) (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id))
    goal = wk-mval-trans b IH
  in
  goal
lookup-wk (γ ·﹝ M ╎ p ╎ K ﹞) (there i) =
  let
    IH : WkMVal (omval-to-mval γ (GCM.lookup i γ)) (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id))
    IH = lookup-wk γ i
    a : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (wk-omval (Wk.wk-wk wk-id) (GCM.lookup i γ))) (omval-to-mval γ (wk-omval wk-id (GCM.lookup i γ)))
    a = omval-wk-drop₂ M p K (GCM.lookup i γ) wk-id γ
    b : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (wk-omval (Wk.wk-wk wk-id) (GCM.lookup i γ))) (omval-to-mval γ (GCM.lookup i γ))
    b = subst (λ x → WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (wk-omval (Wk.wk-wk wk-id) (GCM.lookup i γ))) (omval-to-mval γ x)) (wk-omval-id-β {𝐖 = GCM.lookup i γ}) a
    goal : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (wk-omval (Wk.wk-wk wk-id) (GCM.lookup i γ))) (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id))
    goal = wk-mval-trans b IH
  in
  goal
lookup-wk (γ · unit) here = wk-unitᵛ
lookup-wk (γ · (inl 𝐕)) here = wk-inlᵛ (omval-wk 𝐕 (menv-wk-omval (menv-id γ) (inl 𝐕)))
lookup-wk (γ · (inr 𝐕)) here = wk-inrᵛ (omval-wk 𝐕 (menv-wk-omval (menv-id γ) (inr 𝐕)))
lookup-wk (γ · pair 𝐕 𝐖) here =
  let
    LHS : WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-omval (wk-wk wk-id) 𝐕)) (omval-to-mval γ 𝐕)
    LHS = subst (λ x → WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-omval (wk-wk wk-id) 𝐕)) (omval-to-mval γ x)) (wk-omval-id-β {𝐖 = 𝐕}) (omval-wk-drop₁ (pair 𝐕 𝐖) 𝐕 wk-id γ)

    RHS : WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-omval (wk-wk wk-id) 𝐖)) (omval-to-mval γ 𝐖)
    RHS = subst (λ x → WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-omval (wk-wk wk-id) 𝐖)) (omval-to-mval γ x)) (wk-omval-id-β {𝐖 = 𝐖}) (omval-wk-drop₁ (pair 𝐕 𝐖) 𝐖 wk-id γ)
  in
  wk-pairᵛ LHS RHS
lookup-wk (γ · lam M) here = wk-cloᵛ (wk-wk wk-id) refl (wk-menv-wk (omval-to-mval γ (lam M)) wk-menv-id)
lookup-wk (γ · var i) here = wk-mval-id
lookup-wk (γ · dat N) here = wk-datᵛ
lookup-wk (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here = wk-jumpᵛ wk-id (sym (wk-comp-id-β x)) wk-menv-id wk-cstack-id


eval-wk : (γ : GCM.MEnv Γ) → (W : Γ ⊢ᵛ X) → WkMVal (omval-to-mval γ (GCM.eval γ W)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id))
eval-wk γ (var i) = lookup-wk γ i
eval-wk γ (lam M) = wk-mval-id
eval-wk γ (pair V W) = wk-pairᵛ (eval-wk γ V) (eval-wk γ W)
eval-wk γ (inl V) = wk-inlᵛ (eval-wk γ V)
eval-wk γ (inr V) = wk-inrᵛ (eval-wk γ V)
eval-wk γ unit = wk-mval-id
eval-wk γ (dat D) = wk-mval-id
eval-wk γ (op o args) rewrite eval-args-comm γ args = wk-mval-id


proj₁-wk-mval-wk : (𝐖 : GCM.OMVal Γ (X `× Y)) → (γ : GCM.MEnv Γ) →  WkMVal (omval-to-mval γ (GCM.proj₁-omval γ 𝐖)) (M.proj₁-val (omval-to-mval γ 𝐖))
proj₁-wk-mval-wk (pair 𝐕 𝐖) ⋄ = wk-mval-id
proj₁-wk-mval-wk (pair 𝐕 𝐖) (γ · x) = wk-mval-id
proj₁-wk-mval-wk (pair 𝐕 𝐖) (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) = wk-mval-id
proj₁-wk-mval-wk (var here) (γ · pair 𝐕 𝐖) =
  let
    IH = proj₁-wk-mval-wk (pair 𝐕 𝐖) γ
    a : WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-omval (Wk.wk-wk wk-id) 𝐕)) (omval-to-mval γ (wk-omval wk-id 𝐕))
    a = omval-wk-drop₁ (pair 𝐕 𝐖) 𝐕 wk-id γ
    b : WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-omval (Wk.wk-wk wk-id) 𝐕)) (omval-to-mval γ 𝐕)
    b = subst (λ x → WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-omval (Wk.wk-wk wk-id) 𝐕)) (omval-to-mval γ x)) (wk-omval-id-β {𝐖 = 𝐕}) a
  in
  wk-mval-trans b IH
proj₁-wk-mval-wk (var here) (γ · var i) =
  let
    a : WkMVal (omval-to-mval (γ · var i) (proj₁-omval (γ · var i) (var here))) (omval-to-mval γ (wk-omval wk-id (proj₁-omval γ (var i))))
    a = omval-wk-drop₁ (var i) (proj₁-omval γ (var i)) wk-id γ
    c : WkMVal (omval-to-mval (γ · var i) (proj₁-omval (γ · var i) (var here))) (omval-to-mval γ (proj₁-omval γ (var i)))
    c = subst (λ x → WkMVal (omval-to-mval (γ · var i) (proj₁-omval (γ · var i) (var here))) (omval-to-mval γ x)) (wk-omval-id-β {𝐖 = proj₁-omval γ (var i)}) a
  in
  wk-mval-trans c (proj₁-wk-mval-wk (var i) γ)
proj₁-wk-mval-wk (var (there i)) (γ · 𝐖) =
  let
    a : WkMVal (omval-to-mval (γ · 𝐖) (proj₁-omval (γ · 𝐖) (var (there i)))) (omval-to-mval γ (wk-omval wk-id (proj₁-omval γ (var i))))
    a = omval-wk-drop₁ 𝐖 (proj₁-omval γ (var i)) wk-id γ
    c : WkMVal (omval-to-mval (γ · 𝐖) (proj₁-omval (γ · 𝐖) (var (there i)))) (omval-to-mval γ (proj₁-omval γ (var i)))
    c = subst (λ x → WkMVal (omval-to-mval (γ · 𝐖) (proj₁-omval (γ · 𝐖) (var (there i)))) (omval-to-mval γ x)) (wk-omval-id-β {𝐖 = proj₁-omval γ (var i)}) a
  in
  wk-mval-trans c (proj₁-wk-mval-wk (var i) γ)
proj₁-wk-mval-wk (var (there i)) (γ ·﹝ M ╎ p ╎ K ﹞) =
  let
    a : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (proj₁-omval (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)))) (omval-to-mval γ (wk-omval wk-id (proj₁-omval γ (var i))))
    a = omval-wk-drop₂ M p K (proj₁-omval γ (var i)) wk-id γ
    c : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (proj₁-omval (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)))) (omval-to-mval γ (proj₁-omval γ (var i)))
    c = subst (λ x → WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (proj₁-omval (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)))) (omval-to-mval γ x)) (wk-omval-id-β {𝐖 = proj₁-omval γ (var i)}) a
  in
  wk-mval-trans c (proj₁-wk-mval-wk (var i) γ)

proj₂-wk-mval-wk : (𝐖 : GCM.OMVal Γ (X `× Y)) → (γ : GCM.MEnv Γ) →  WkMVal (omval-to-mval γ (GCM.proj₂-omval γ 𝐖)) (M.proj₂-val (omval-to-mval γ 𝐖))
proj₂-wk-mval-wk (pair 𝐕 𝐖) ⋄ = wk-mval-id
proj₂-wk-mval-wk (pair 𝐕 𝐖) (γ · x) = wk-mval-id
proj₂-wk-mval-wk (pair 𝐕 𝐖) (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) = wk-mval-id
proj₂-wk-mval-wk (var here) (γ · pair 𝐕 𝐖) =
  let
    IH = proj₂-wk-mval-wk (pair 𝐕 𝐖) γ
    a : WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-omval (Wk.wk-wk wk-id) 𝐖)) (omval-to-mval γ (wk-omval wk-id 𝐖))
    a = omval-wk-drop₁ (pair 𝐕 𝐖) 𝐖 wk-id γ
    b : WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-omval (Wk.wk-wk wk-id) 𝐖)) (omval-to-mval γ 𝐖)
    b = subst (λ x → WkMVal (omval-to-mval (γ · pair 𝐕 𝐖) (wk-omval (Wk.wk-wk wk-id) 𝐖)) (omval-to-mval γ x)) (wk-omval-id-β {𝐖 = 𝐖}) a
  in
  wk-mval-trans b IH
proj₂-wk-mval-wk (var here) (γ · var i) =
  let
    a : WkMVal (omval-to-mval (γ · var i) (proj₂-omval (γ · var i) (var here))) (omval-to-mval γ (wk-omval wk-id (proj₂-omval γ (var i))))
    a = omval-wk-drop₁ (var i) (proj₂-omval γ (var i)) wk-id γ
    c : WkMVal (omval-to-mval (γ · var i) (proj₂-omval (γ · var i) (var here))) (omval-to-mval γ (proj₂-omval γ (var i)))
    c = subst (λ x → WkMVal (omval-to-mval (γ · var i) (proj₂-omval (γ · var i) (var here))) (omval-to-mval γ x)) (wk-omval-id-β {𝐖 = proj₂-omval γ (var i)}) a
  in
  wk-mval-trans c (proj₂-wk-mval-wk (var i) γ)
proj₂-wk-mval-wk (var (there i)) (γ · 𝐖) =
  let
    a : WkMVal (omval-to-mval (γ · 𝐖) (proj₂-omval (γ · 𝐖) (var (there i)))) (omval-to-mval γ (wk-omval wk-id (proj₂-omval γ (var i))))
    a = omval-wk-drop₁ 𝐖 (proj₂-omval γ (var i)) wk-id γ
    c : WkMVal (omval-to-mval (γ · 𝐖) (proj₂-omval (γ · 𝐖) (var (there i)))) (omval-to-mval γ (proj₂-omval γ (var i)))
    c = subst (λ x → WkMVal (omval-to-mval (γ · 𝐖) (proj₂-omval (γ · 𝐖) (var (there i)))) (omval-to-mval γ x)) (wk-omval-id-β {𝐖 = proj₂-omval γ (var i)}) a
  in
  wk-mval-trans c (proj₂-wk-mval-wk (var i) γ)
proj₂-wk-mval-wk (var (there i)) (γ ·﹝ M ╎ p ╎ K ﹞) =
  let
    a : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (proj₂-omval (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)))) (omval-to-mval γ (wk-omval wk-id (proj₂-omval γ (var i))))
    a = omval-wk-drop₂ M p K (proj₂-omval γ (var i)) wk-id γ
    c : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (proj₂-omval (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)))) (omval-to-mval γ (proj₂-omval γ (var i)))
    c = subst (λ x → WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (proj₂-omval (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)))) (omval-to-mval γ x)) (wk-omval-id-β {𝐖 = proj₂-omval γ (var i)}) a
  in
  wk-mval-trans c (proj₂-wk-mval-wk (var i) γ)

eval₁-wk : (γ : GCM.MEnv Γ) → (W : Γ ⊢ᵛ (X `× Y)) → WkMVal (omval-to-mval γ (proj₁-omval γ (GCM.eval γ W))) (proj₁-val (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)))
eval₁-wk γ W =
  let
    ek : WkMVal (omval-to-mval γ (proj₁-omval γ (GCM.eval γ W))) (proj₁-val (omval-to-mval γ (GCM.eval γ W)))
    ek = proj₁-wk-mval-wk (GCM.eval γ W) γ
    goal : WkMVal (omval-to-mval γ (proj₁-omval γ (GCM.eval γ W))) (proj₁-val (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)))
    goal = wk-mval-trans ek (proj₁-wk (omval-to-mval γ (GCM.eval γ W)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)) (eval-wk γ W))
  in
  goal

eval₂-wk : (γ : GCM.MEnv Γ) → (W : Γ ⊢ᵛ (X `× Y)) → WkMVal (omval-to-mval (γ · proj₁-omval γ (GCM.eval γ W)) (wk-omval (Wk.wk-wk wk-id) (proj₂-omval γ (GCM.eval γ W)))) (proj₂-val (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)))
eval₂-wk γ W =
  let
    ek : WkMVal (omval-to-mval γ (proj₂-omval γ (GCM.eval γ W))) (proj₂-val (omval-to-mval γ (GCM.eval γ W)))
    ek = proj₂-wk-mval-wk (GCM.eval γ W) γ
    a : WkMVal (omval-to-mval γ (proj₂-omval γ (GCM.eval γ W))) (proj₂-val (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)))
    a = wk-mval-trans ek (proj₂-wk (omval-to-mval γ (GCM.eval γ W)) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)) (eval-wk γ W))
    b : WkMVal (omval-to-mval (γ · proj₁-omval γ (GCM.eval γ W)) (wk-omval (Wk.wk-wk wk-id) (proj₂-omval γ (GCM.eval γ W)))) (omval-to-mval γ (wk-omval wk-id (proj₂-omval γ (GCM.eval γ W))))
    b = omval-wk-drop₁ (proj₁-omval γ (GCM.eval γ W)) (proj₂-omval γ (GCM.eval γ W)) wk-id γ
    c : WkMVal (omval-to-mval (γ · proj₁-omval γ (GCM.eval γ W)) (wk-omval (Wk.wk-wk wk-id) (proj₂-omval γ (GCM.eval γ W)))) (omval-to-mval γ (proj₂-omval γ (GCM.eval γ W)))
    c = subst (λ x → WkMVal (omval-to-mval (γ · proj₁-omval γ (GCM.eval γ W)) (wk-omval (Wk.wk-wk wk-id) (proj₂-omval γ (GCM.eval γ W)))) (omval-to-mval γ x)) (wk-omval-id-β {𝐖 = proj₂-omval γ (GCM.eval γ W)}) b
    goal : WkMVal (omval-to-mval (γ · proj₁-omval γ (GCM.eval γ W)) (wk-omval (Wk.wk-wk wk-id) (proj₂-omval γ (GCM.eval γ W)))) (proj₂-val (M.eval W (gcmenv-to-menv γ WkExt.wkext-id)))
    goal = wk-mval-trans c a
  in
  goal

--------------------------------------------------------------------------
---- lemmas for app→ case

ctx-clo-to-comp-wk : (γ : GCM.MEnv Γ) → (𝐖 : GCM.OMVal Γ (X `⇒ Y)) → Γ ⊇ proj₁ (clo-to-comp (omval-to-mval γ 𝐖))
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
clo-gc-lookup-gc (γ · dat N) (there i) (wkext-wk p) = clo-gc-lookup-gc γ i p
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

    b-goal :   lam-to-comp (γ · 𝐖) (wk-omval (wk-wk wk-id) (GCM.lookup i γ)) ≡ wk-comp (wk-cong a-goal) (proj₁ (proj₂ (clo-to-comp (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)))))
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
clo-gc (γ · dat N) (Syntax.var (there i)) (wkext-wk p) = clo-gc γ (Syntax.var i) p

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

    b-goal₀ : lam-to-comp (γ ·﹝ M ╎ p₁ ╎ K ﹞) (wk-omval (wk-wk wk-id) (GCM.lookup i γ)) ≡ wk-comp (wk-cong (wk-wk wk-id)) (lam-to-comp γ (GCM.lookup i γ))
    b-goal₀ = sym (lam-to-comp-comm (γ ·﹝ M ╎ p₁ ╎ K ﹞) γ i (menv-wk-jump (menv-id γ) M p₁ K))
    b-goal :   lam-to-comp (EvalGC.ψ-gc (lookup-gc (γ ·﹝ M ╎ p₁ ╎ K ﹞) {π = wk-id} WkExt.wkext-id (there i))) (EvalGC.result (lookup-gc (γ ·﹝ M ╎ p₁ ╎ K ﹞) {π = wk-id} WkExt.wkext-id (there i)))
             ≡ wk-comp (wk-cong (wk-wk IHa)) (proj₁ (proj₂ (clo-to-comp (M.lookup i (gcmenv-to-menv γ WkExt.wkext-id)))))
    b-goal = trans b-goal₀ (cong (wk-comp (wk-cong (wk-wk wk-id))) IHb)
  in
  wk-wk IHa , b-goal , wk-menv-wk (jumpᵛ M (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ p₁ K)) IHc
clo-gc (γ ·﹝ M ╎ p₁ ╎ K ﹞) (Syntax.var (there i)) (wkext-wk p) = clo-gc γ (var i) p

--------------------------------------------------------------------------
---- lemmas for case→ case

case-wkc₀ : (γ : GCM.MEnv Γ) → (V : OMVal Γ (X `+ Y)) → (t : OMValTerm V) → (M : (Γ ∙ X) ⊢ᶜ Z) → (N : (Γ ∙ Y) ⊢ᶜ Z) → {π : Γ ⊇ Δ} → (p : WkExt π) → (K : GCM.CStack Δ Z)
           → (M.eval-case₀ (omval-to-mval γ V) M N (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ p K)) ≡ (gcmcstate-to-mcstate (GCM.eval-case₀ γ V t M N p K))
case-wkc₀ γ (inl V) (is-inl 𝐕) M N p K rewrite (gcstackeq (menv-wk-omval (menv-id γ) V) (WkExt.wkext-wk p) p K) = refl
case-wkc₀ γ (inr V) (is-inr 𝐕) M N p K rewrite (gcstackeq (menv-wk-omval (menv-id γ) V) (WkExt.wkext-wk p) p K) = refl

eval-case₀-wk : {𝐕 𝐖 : MVal (X `+ Y)} → WkMVal 𝐕 𝐖 → (M : (Γ ∙ X) ⊢ᶜ Z) → (N : (Γ ∙ Y) ⊢ᶜ Z) → (γ : M.MEnv Γ) → (K : M.CStack Z) → WkCState (M.eval-case₀ 𝐕 M N γ K) (M.eval-case₀ 𝐖 M N γ K)
eval-case₀-wk (wk-inlᵛ wkm) M N γ K = wk-cstate-comp wk-id (sym (wk-comp-id-β M)) (wk-menv-cong wkm wk-menv-id) wk-cstack-id
eval-case₀-wk (wk-inrᵛ wkm) M N γ K = wk-cstate-comp wk-id (sym (wk-comp-id-β N)) (wk-menv-cong wkm wk-menv-id) wk-cstack-id

eval-sum-wk : (γ : GCM.MEnv Γ) → (𝐕 : OMVal Γ (X `+ Y)) → WkMVal (omval-to-mval γ (wk-omval (proj₁ (proj₂ (eval-sum γ 𝐕))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ 𝐕))))))) (omval-to-mval γ 𝐕)
eval-sum-wk γ (inl 𝐕) rewrite wk-omval-id-β {𝐖 = 𝐕} = wk-mval-id
eval-sum-wk γ (inr 𝐕) rewrite wk-omval-id-β {𝐖 = 𝐕} = wk-mval-id
eval-sum-wk (γ · 𝐕) (var here) =
  let
    IH : WkMVal (omval-to-mval γ (wk-omval (proj₁ (proj₂ (eval-sum γ 𝐕))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ 𝐕))))))) (omval-to-mval γ 𝐕)
    IH = eval-sum-wk γ 𝐕
    goal₀ : WkMVal (omval-to-mval (γ · 𝐕) (wk-omval (Wk.wk-wk (proj₁ (proj₂ (eval-sum γ 𝐕)))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ 𝐕)))))))
                   (omval-to-mval γ (wk-omval (proj₁ (proj₂ (eval-sum γ 𝐕))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ 𝐕)))))))
    goal₀ = omval-wk-drop₁ 𝐕 (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ 𝐕))))) (proj₁ (proj₂ (eval-sum γ 𝐕))) γ
    goal : WkMVal (omval-to-mval (γ · 𝐕) (wk-omval (proj₁ (proj₂ (eval-sum (γ · 𝐕) (var here)))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum (γ · 𝐕) (var here)))))))) (omval-to-mval γ 𝐕)
    goal = wk-mval-trans goal₀ IH
  in
  goal
eval-sum-wk (γ · 𝐕) (var (there i)) =
  let
    IH = eval-sum-wk γ (var i)
    goal₀ : WkMVal (omval-to-mval (γ · 𝐕) (wk-omval (Wk.wk-wk (proj₁ (proj₂ (eval-sum γ (var i))))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i)))))))) (omval-to-mval γ (wk-omval (proj₁ (proj₂ (eval-sum γ (var i)))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i))))))))
    goal₀ = omval-wk-drop₁ 𝐕 (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i)))))) (proj₁ (proj₂ (eval-sum γ (var i)))) γ
    goal : WkMVal (omval-to-mval (γ · 𝐕) (wk-omval (Wk.wk-wk (proj₁ (proj₂ (eval-sum γ (var i))))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i)))))))) (omval-to-mval γ (var i))
    goal = wk-mval-trans goal₀ IH
  in
  goal
eval-sum-wk (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)) =
  let
    IH = eval-sum-wk γ (var i)
    goal₀ : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (wk-omval (Wk.wk-wk (proj₁ (proj₂ (eval-sum γ (var i))))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i)))))))) (omval-to-mval γ (wk-omval (proj₁ (proj₂ (eval-sum γ (var i)))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i))))))))
    goal₀ = omval-wk-drop₂ M p K (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i)))))) (proj₁ (proj₂ (eval-sum γ (var i)))) γ
    goal : WkMVal (omval-to-mval (γ ·﹝ M ╎ p ╎ K ﹞) (wk-omval (Wk.wk-wk (proj₁ (proj₂ (eval-sum γ (var i))))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (var i)))))))) (omval-to-mval γ (var i))
    goal = wk-mval-trans goal₀ IH
  in
  goal

case-wkc : (γ : GCM.MEnv Γ) → (V : Γ ⊢ᵛ (X `+ Y)) → (M : (Γ ∙ X) ⊢ᶜ Z) → (N : (Γ ∙ Y) ⊢ᶜ Z) → {π : Γ ⊇ Δ} → (p : WkExt π) → (K : GCM.CStack Δ Z)
           → WkCState (gcmcstate-to-mcstate (GCM.eval-case γ V M N p K)) (M.eval-case V M N (gcmenv-to-menv γ wkext-id) (gcmcstack-to-mcstack γ p K))
case-wkc γ V M N p K =
  let
    e = eval-sum γ (GCM.eval γ V)
    π = proj₁ (proj₂ e)
    W = wk-omval π (proj₁ (proj₂ (proj₂ (proj₂ e))))
    wt = wk-omval-term π (proj₂ (proj₂ (proj₂ (proj₂ e))))

    g : WkMVal (omval-to-mval γ (wk-omval (proj₁ (proj₂ (eval-sum γ (GCM.eval γ V)))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (GCM.eval γ V)))))))) (omval-to-mval γ (GCM.eval γ V))
    g = eval-sum-wk γ (GCM.eval γ V)

    f : WkMVal (omval-to-mval γ (GCM.eval γ V)) (M.eval V (gcmenv-to-menv γ WkExt.wkext-id))
    f = eval-wk γ V

    h : WkMVal (omval-to-mval γ (wk-omval (proj₁ (proj₂ (eval-sum γ (GCM.eval γ V)))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (GCM.eval γ V)))))))) (M.eval V (gcmenv-to-menv γ WkExt.wkext-id))
    h = wk-mval-trans g f

    goal₀ : WkCState (M.eval-case₀ (omval-to-mval γ (wk-omval (proj₁ (proj₂ (eval-sum γ (GCM.eval γ V)))) (proj₁ (proj₂ (proj₂ (proj₂ (eval-sum γ (GCM.eval γ V)))))))) M N (gcmenv-to-menv γ WkExt.wkext-id) (gcmcstack-to-mcstack γ p K))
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
    wkcs : WkCStack (gcmcstack-to-mcstack (γ · proj₁-omval γ (GCM.eval γ W) · wk-omval (Wk.wk-wk wk-id) (proj₂-omval γ (GCM.eval γ W))) (WkExt.wkext-wk (WkExt.wkext-wk p)) K) (gcmcstack-to-mcstack γ p K)
    wkcs = subst (λ x → WkCStack x (gcmcstack-to-mcstack γ p K)) (sym (gcstackeq (menv-wk-omval (menv-wk-omval (menv-id γ) (proj₁-omval γ (GCM.eval γ W))) (wk-omval (Wk.wk-wk wk-id) (proj₂-omval γ (GCM.eval γ W)))) (WkExt.wkext-wk (WkExt.wkext-wk p)) p K)) wk-cstack-id
    eqv : ⟨ M ╎ gcmenv-to-menv γ wkext-id · M.eval₁ W (gcmenv-to-menv γ wkext-id) · M.eval₂ W (gcmenv-to-menv γ wkext-id) ╎ gcmcstack-to-mcstack γ p K ⟩ ≈ᴹ
          ⟨ M ╎ gcmenv-to-menv γ wkext-id · omval-to-mval γ (GCM.eval₁ W γ) · omval-to-mval (γ · GCM.eval₁ W γ) (wk-omval (wk-wk wk-id) (GCM.eval₂ W γ)) ╎
                  gcmcstack-to-mcstack (γ · GCM.eval₁ W γ · wk-omval (wk-wk wk-id) (GCM.eval₂ W γ)) (WkExt.wkext-wk (WkExt.wkext-wk p)) K ⟩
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
    mv₁ = wk-omval π₃ (EvalGC.result (eval-gc γ p W))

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

    wkm₁₁ : WkMVal (omval-to-mval (proj₁ (gc γ (MEnvExtSplit.p-part₂ (MEnvDiamondSplit.mid-split squashed)))) (wk-omval π₃ (EvalGC.result (eval-gc γ p W)))) (omval-to-mval (EvalGC.ψ-gc (eval-gc γ p W)) (EvalGC.result (eval-gc γ p W)))
    wkm₁₁ = omval-wk (EvalGC.result (eval-gc γ p W)) mx₂

    wkm₁ : WkMVal (omval-to-mval (proj₁ gc₁) (wk-omval π₃ (EvalGC.result (eval-gc γ p W)))) (omval-to-mval (EvalGC.ψ-gc (eval-gc γ p W)) (EvalGC.result (eval-gc γ p W)))
    wkm₁ = wkm₁₁

    wkm : WkMVal (omval-to-mval (proj₁ gc₁) (wk-omval π₃ (EvalGC.result (eval-gc γ p W)))) (M.eval W (gcmenv-to-menv γ WkExt.wkext-id))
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
