{-# OPTIONS --no-postfix-projections #-}

import Inception.IncSum.Syntax as Syntax using (Ty)
open import Inception.Param.Theory using (Theory)
module Inception.IncSum.GCMachineProps (𝕋 : Theory) (ℛ : Syntax.Ty 𝕋) where

open import Inception.IncSum.Syntax 𝕋
open import Inception.Prelude
open import Inception.Rewriting

open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; subst₂; cong; cong₂; sym; dcong₂; trans)

open import Inception.IncSum.GCMachine 𝕋 ℛ as GCM renaming (_→ᶜ_ to _→ᴳ_)
open import Inception.IncSum.Machine 𝕋 ℛ as M renaming (_→ᶜ_ to _→ᴹ_)

open import Inception.IncSum.MachineProps 𝕋 ℛ as MProps

open import Data.Vec

--------------------------------------------------------------------------

menvext-to-wkext : {π : Γ ⊇ Δ} {γ : GCM.MEnv Γ} {δ : GCM.MEnv Δ} → MEnvExt π γ δ → WkExt π
menvext-to-wkext {π = wk-ε} {γ = ⋄} {δ = ⋄} (menv-id γ) = wkext-id
menvext-to-wkext {π = wk-cong π} {γ = γ · x} {δ = δ · _} (menv-id γ₁) = wkext-id
menvext-to-wkext {π = wk-cong π} {γ = γ · x} {δ = δ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞} ()
menvext-to-wkext {π = wk-cong π} {γ = γ ·﹝ x ╎ x₁ ╎ x₂ ﹞} {δ = δ · x₃} ()
menvext-to-wkext {π = wk-cong π} {γ = γ ·﹝ x ╎ x₁ ╎ x₂ ﹞} {δ = δ ·﹝ _ ╎ _ ╎ _ ﹞} (menv-id γ₁) = wkext-id
menvext-to-wkext {π = wk-wk π} {γ = γ · x} {δ = ⋄} (menv-wk-omval mx 𝐖) = wkext-wk (menvext-to-wkext mx)
menvext-to-wkext {π = wk-wk π} {γ = γ · x} {δ = δ · x₁} (menv-wk-omval mx 𝐖) = wkext-wk (menvext-to-wkext mx)
menvext-to-wkext {π = wk-wk π} {γ = γ · x} {δ = δ ·﹝ x₁ ╎ x₂ ╎ x₃ ﹞} (menv-wk-omval mx 𝐖) = wkext-wk (menvext-to-wkext mx)
menvext-to-wkext {π = wk-wk π} {γ = γ ·﹝ x ╎ x₁ ╎ x₂ ﹞} {δ = ⋄} (menv-wk-jump mx M r K) = wkext-wk (menvext-to-wkext mx)
menvext-to-wkext {π = wk-wk π} {γ = γ ·﹝ x ╎ x₁ ╎ x₂ ﹞} {δ = δ · x₃} (menv-wk-jump mx M r K) = wkext-wk (menvext-to-wkext mx)
menvext-to-wkext {π = wk-wk π} {γ = γ ·﹝ x ╎ x₁ ╎ x₂ ﹞} {δ = δ ·﹝ x₃ ╎ x₄ ╎ x₅ ﹞} (menv-wk-jump mx M r K) = wkext-wk (menvext-to-wkext mx)

wkext-π-uniq : {π₁ π₂ : Γ ⊇ Δ} → WkExt π₁ → WkExt π₂ → π₁ ≡ π₂
wkext-π-uniq {π₁ = wk-ε} {π₂ = wk-ε} wkext-id wkext-id = refl
wkext-π-uniq {π₁ = wk-cong π₁} {π₂ = wk-cong π₂} wkext-id wkext-id = cong wk-cong (wkext-π-uniq wkext-id wkext-id)
wkext-π-uniq {π₁ = wk-cong π₁} {π₂ = wk-wk π₂} wkext-id (wkext-wk p₂) = ql (wk-absurd π₂ π₁) _
wkext-π-uniq {π₁ = wk-wk π₁} {π₂ = wk-cong π₂} (wkext-wk p₁) wkext-id = ql (wk-absurd wk-id π₁) _
wkext-π-uniq {π₁ = wk-wk π₁} {π₂ = wk-wk π₂} (wkext-wk p₁) (wkext-wk p₂) = cong wk-wk (wkext-π-uniq p₁ p₂)

wkext-uniq : {π : Γ ⊇ Δ} → (p₁ : WkExt π) → (p₂ : WkExt π) → p₁ ≡ p₂
wkext-uniq wkext-id wkext-id = refl
wkext-uniq (wkext-wk p₁) (wkext-wk p₂) = cong wkext-wk (wkext-uniq p₁ p₂)

open GCM.EvalGC
open GCM.WkExtSplit
open GCM.DiamondSplit

wk-omval-id-β : {𝐖 : GCM.OMVal Γ X} → wk-omval wk-id 𝐖 ≡ 𝐖
wk-omval-id-β {𝐖 = unit} = refl
wk-omval-id-β {𝐖 = pair 𝐕 𝐖} = cong₂ pair wk-omval-id-β wk-omval-id-β
wk-omval-id-β {𝐖 = lam M} = cong lam (wk-comp-id-β M)
wk-omval-id-β {𝐖 = inl 𝐖} = cong inl wk-omval-id-β
wk-omval-id-β {𝐖 = inr 𝐖} = cong inr wk-omval-id-β
wk-omval-id-β {𝐖 = var i} = refl
wk-omval-id-β {𝐖 = param c} = refl

gc-wkext-id : (γ : GCM.MEnv Γ) → proj₁ (gc γ wkext-id) ≡ γ
gc-wkext-id ⋄ = refl
gc-wkext-id (γ · x) = refl
gc-wkext-id (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) = refl

gc-menvext-l : (γ : GCM.MEnv Γ) → (δ : GCM.MEnv Δ) → {π₁ : Γ ⊇ Ψ} → (p₁ : WkExt π₁) → {π₂ : Ψ ⊇ Δ} → (p₂ : WkExt π₂) → {π₃ : Γ ⊇ Δ} → (MEnvExt π₃ γ δ) → MEnvExt π₂ (proj₁ (gc γ p₁)) δ
gc-menvext-l γ δ {π₁ = π₁} wkext-id wkext-id (menv-id γ₁) rewrite gc-wkext-id γ = menv-id γ
gc-menvext-l γ δ {π₁ = π₁} wkext-id wkext-id (menv-wk-omval {π = π} mx 𝐖) rewrite gc-wkext-id γ = ql (wk-absurd wk-id π) _
gc-menvext-l γ δ {π₁ = π₁} wkext-id wkext-id (menv-wk-jump {π = π} mx M r K) rewrite gc-wkext-id γ = ql (wk-absurd wk-id π) _
gc-menvext-l γ δ {π₁ = π₁} wkext-id {π₂ = wk-wk π₂} (wkext-wk p₂) (menv-id γ₁) = ql (wk-absurd wk-id π₂) _
gc-menvext-l (γ · 𝐖) δ {π₁ = π₁} wkext-id {π₂ = wk-wk π₂} (wkext-wk p₂) (menv-wk-omval {π = π₃} mx 𝐖) rewrite gc-wkext-id (γ · 𝐖) =
  let
    m : MEnvExt π₂ γ δ
    m = subst (λ x → MEnvExt x γ δ) (wkext-π-uniq (menvext-to-wkext mx) p₂) mx
  in
  menv-wk-omval m 𝐖
gc-menvext-l (γ ·﹝ M ╎ r ╎ K ﹞) δ {π₁ = π₁} wkext-id {π₂ = wk-wk π₂} (wkext-wk p₂) (menv-wk-jump {π = π₃} mx M r K) rewrite gc-wkext-id (γ ·﹝ M ╎ r ╎ K ﹞) =
  let
    m : MEnvExt π₂ γ δ
    m = subst (λ x → MEnvExt x γ δ) (wkext-π-uniq (menvext-to-wkext mx) p₂) mx
  in
  menv-wk-jump m M r K
gc-menvext-l γ δ {π₁ = wk-wk π₁} (wkext-wk p₁) {π₂ = π₂} p₂ {π₃ = π₃} (menv-id γ₁) = ql (wk-absurd wk-id (wk-trans π₁ π₂)) _
gc-menvext-l γ δ (wkext-wk p₁) p₂ (menv-wk-omval mx 𝐖) = gc-menvext-l _ δ p₁ p₂ mx
gc-menvext-l γ δ (wkext-wk p₁) p₂ (menv-wk-jump mx M r K) = gc-menvext-l _ δ p₁ p₂ mx

lookup-ctx-wk : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → (𝐖 : OMVal Γ Y) → (Ψ-gc (lookup-gc (γ · 𝐖) wkext-id (there i))) ⊇ (Ψ-gc (lookup-gc γ wkext-id i))
lookup-ctx-wk ⋄ () 𝐖
lookup-ctx-wk (γ · x) here 𝐖 = Wk.wk-wk wk-id
lookup-ctx-wk (γ · x) (there i) 𝐖 = Wk.wk-wk wk-id
lookup-ctx-wk (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here 𝐖 = Wk.wk-wk wk-id
lookup-ctx-wk (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) 𝐖 = Wk.wk-wk wk-id

lookup-ctx-label-wk : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → (M : (Γ ∙ `𝓅) ⊢ᶜ Y) → {ρ : Γ ⊇ Δ} → (r : WkExt ρ) → (K : GCM.CStack Δ Y)
                      → (Ψ-gc (lookup-gc (γ ·﹝ M ╎ r ╎ K ﹞) wkext-id (there i))) ⊇ (Ψ-gc (lookup-gc γ wkext-id i))
lookup-ctx-label-wk ⋄ () M r K
lookup-ctx-label-wk (γ · x) here M r K = Wk.wk-wk wk-id
lookup-ctx-label-wk (γ · x) (there i) M r K = Wk.wk-wk wk-id
lookup-ctx-label-wk (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here M r K = Wk.wk-wk wk-id
lookup-ctx-label-wk (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) M r K = Wk.wk-wk wk-id

lookup-there-eq : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → (𝐖 : OMVal Γ Y) → wk-omval (lookup-ctx-wk γ i 𝐖) (result (lookup-gc γ wkext-id i)) ≡ (result (lookup-gc (γ · 𝐖) wkext-id (there i)))
lookup-there-eq ⋄ () 𝐖
lookup-there-eq (γ · x) here 𝐖 = refl
lookup-there-eq (γ · x) (there i) 𝐖 = refl
lookup-there-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here 𝐖 = refl
lookup-there-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) 𝐖 = refl

lookup-gc-menvext : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → (𝐖 : OMVal Γ Y) → MEnvExt (lookup-ctx-wk γ i 𝐖) (γ · 𝐖) (ψ-gc (lookup-gc γ wkext-id i))
lookup-gc-menvext ⋄ () 𝐖
lookup-gc-menvext (γ · x) here 𝐖 = menv-wk-omval (menv-id (γ · x)) 𝐖
lookup-gc-menvext (γ · x) (there i) 𝐖 = menv-wk-omval (menv-id (γ · x)) 𝐖
lookup-gc-menvext (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here 𝐖 = menv-wk-omval (menv-id (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞)) 𝐖
lookup-gc-menvext (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) 𝐖 = menv-wk-omval (menv-id (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞)) 𝐖

lookup-gc-label-menvext : (γ : GCM.MEnv Γ) → (i : Γ ∋ X) → (M : (Γ ∙ `𝓅) ⊢ᶜ Y) → {ρ : Γ ⊇ Δ} → (r : WkExt ρ) → (K : GCM.CStack Δ Y) → MEnvExt (lookup-ctx-label-wk γ i M r K) (γ ·﹝ M ╎ r ╎ K ﹞) (ψ-gc (lookup-gc γ wkext-id i))
lookup-gc-label-menvext ⋄ () M r K
lookup-gc-label-menvext (γ · x) here M r K = menv-wk-jump (menv-id (γ · x)) M r K
lookup-gc-label-menvext (γ · x) (there i) M r K = menv-wk-jump (menv-id (γ · x)) M r K
lookup-gc-label-menvext (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) here M r K = menv-wk-jump (menv-id (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞)) M r K
lookup-gc-label-menvext (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) M r K = menv-wk-jump (menv-id (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞)) M r K

str-param-id : (γ : GCM.MEnv Γ) → (𝐖 : OMVal Γ `𝓅) → (str-param 𝐖 WkExt.wkext-id γ) ≡ 𝐖
str-param-id ⋄ (param c) = refl
str-param-id (γ · x) (var here) = refl
str-param-id (γ · x) (var (there i)) = refl
str-param-id (γ · x) (param c) = refl
str-param-id (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (var (there i)) = refl
str-param-id (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (param c) = refl


wk-omval-wk-η : (M : OMVal Γ X) → (π : Ψ ⊇ Δ) → (δ : Δ ⊇ Γ) → wk-omval π (wk-omval δ M) ≡ wk-omval (wk-trans π δ) M
wk-omval-wk-η unit π δ = refl
wk-omval-wk-η (pair M N) π δ = cong₂ pair (wk-omval-wk-η M π δ) (wk-omval-wk-η N π δ)
wk-omval-wk-η (lam M) π δ = refl
wk-omval-wk-η (inl V) π δ = cong inl (wk-omval-wk-η V π δ)
wk-omval-wk-η (inr V) π δ = cong inr (wk-omval-wk-η V π δ)
wk-omval-wk-η (var i) π δ = refl
wk-omval-wk-η (param c) π δ = refl


proj₁-wk : (𝐕 𝐖 : M.MVal (X `× Y)) → WkMVal 𝐕 𝐖 → WkMVal (proj₁-val 𝐕) (proj₁-val 𝐖)
proj₁-wk 𝐕 𝐖 (wk-pairᵛ wmv₁ wmv₂) = wmv₁

proj₂-wk : (𝐕 𝐖 : M.MVal (X `× Y)) → WkMVal 𝐕 𝐖 → WkMVal (proj₂-val 𝐕) (proj₂-val 𝐖)
proj₂-wk 𝐕 𝐖 (wk-pairᵛ wmv₁ wmv₂) = wmv₂


eval-gc-wkextid-eq : (γ : GCM.MEnv Γ) → (V : Γ ⊢ᵛ (X `⇒ Y)) → EvalGC.Ψ-gc (eval-gc γ wkext-id V) ≡ Γ
eval-gc-wkextid-eq ⋄ (Syntax.lam x) = refl
eval-gc-wkextid-eq (γ · x) (Syntax.var here) = refl
eval-gc-wkextid-eq (γ · x) (Syntax.var (there i)) = refl
eval-gc-wkextid-eq (γ · x) (Syntax.lam x₁) = refl
eval-gc-wkextid-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (Syntax.var (there i)) = refl
eval-gc-wkextid-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (Syntax.lam x₃) = refl


lookup-gc-id-next : (γ : GCM.MEnv Γ)→ (𝐖 : GCM.OMVal Γ X)  → (i : Γ ∋ Y) → (EvalGC.Ψ-gc (lookup-gc (γ · 𝐖) wkext-id (there i))) ⊇ (EvalGC.Ψ-gc (lookup-gc γ wkext-id i))
lookup-gc-id-next ⋄ 𝐖 ()
lookup-gc-id-next (γ · x) 𝐖 here = Wk.wk-wk wk-id
lookup-gc-id-next (γ · x) 𝐖 (there i) = Wk.wk-wk wk-id
lookup-gc-id-next (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) 𝐖 here = Wk.wk-wk wk-id
lookup-gc-id-next (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) 𝐖 (there i) = Wk.wk-wk wk-id


lookup-gc-l-next : (γ : GCM.MEnv Γ) → (M : (Γ ∙ `𝓅) ⊢ᶜ X) → {ρ : Γ ⊇ Δ} → (r : WkExt ρ) → (K : GCM.CStack Δ X) → (i : Γ ∋ Y) → (EvalGC.Ψ-gc (lookup-gc (γ ·﹝ M ╎ r ╎ K ﹞) wkext-id (there i))) ⊇ (EvalGC.Ψ-gc (lookup-gc γ wkext-id i))
lookup-gc-l-next (γ · x) M r K here = wk-wk wk-id
lookup-gc-l-next (γ · x) M r K (there i) = wk-wk wk-id
lookup-gc-l-next (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) M r K here = wk-wk wk-id
lookup-gc-l-next (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) M r K (there i) = wk-wk wk-id


ctx-lookup-eq : (γ : GCM.MEnv Γ) → (i : Γ ∋ (X `⇒ Y)) → Γ ≡ (EvalGC.Ψ-gc (lookup-gc γ WkExt.wkext-id i))
ctx-lookup-eq (γ · x) here = refl
ctx-lookup-eq (γ · x) (there i) = refl
ctx-lookup-eq (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) = refl


lam-to-comp-id : (γ : GCM.MEnv Γ) → (i : Γ ∋ (X `⇒ Y)) → wk-comp (wk-cong wk-id) (lam-to-comp γ (GCM.lookup i γ)) ≡ lam-to-comp γ (GCM.lookup i γ)
lam-to-comp-id γ i = wk-comp-id-β (lam-to-comp γ (GCM.lookup i γ))


lam-to-comp-wk₁ : (γ : GCM.MEnv Γ) → (𝐕 : OMVal Γ Z) → (π : Γ ⊇ Δ) → (𝐖 : OMVal Δ (X `⇒ Y)) → wk-comp (wk-cong (wk-wk wk-id)) (lam-to-comp γ (wk-omval π 𝐖)) ≡ (lam-to-comp (γ · 𝐕) (wk-omval (Wk.wk-wk π) 𝐖))
lam-to-comp-wk₁ ⋄ 𝐕 wk-ε (lam M) = refl
lam-to-comp-wk₁ (γ · x) 𝐕 (wk-cong π) (lam M) = refl
lam-to-comp-wk₁ (γ · x) 𝐕 (wk-cong π) (var here) = refl
lam-to-comp-wk₁ (γ · x) 𝐕 (wk-cong π) (var (there i)) = refl
lam-to-comp-wk₁ (γ · x) 𝐕 (wk-wk π) (lam M) = refl
lam-to-comp-wk₁ (γ · x) 𝐕 (wk-wk π) (var i) = refl
lam-to-comp-wk₁ (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) 𝐕 (wk-cong π) (lam M) = refl
lam-to-comp-wk₁ (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) 𝐕 (wk-cong π) (var i) = refl
lam-to-comp-wk₁ (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) 𝐕 (wk-wk π) (lam M) = refl
lam-to-comp-wk₁ (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) 𝐕 (wk-wk π) (var i) = refl

lam-to-comp-wk₂ : (γ : GCM.MEnv Γ) → (M : (Γ ∙ `𝓅) ⊢ᶜ Z) → {ρ : Γ ⊇ Ψ} → (r : WkExt ρ) → (K : GCM.CStack Ψ Z) → (π : Γ ⊇ Δ) → (𝐖 : OMVal Δ (X `⇒ Y)) → wk-comp (wk-cong (wk-wk wk-id)) (lam-to-comp γ (wk-omval π 𝐖)) ≡ (lam-to-comp (γ ·﹝ M ╎ r ╎ K ﹞) (wk-omval (Wk.wk-wk π) 𝐖))
lam-to-comp-wk₂ ⋄ M r K wk-ε (lam M₁) = refl
lam-to-comp-wk₂ (γ · x) M r K (wk-cong π) (lam M₁) = refl
lam-to-comp-wk₂ (γ · x) M r K (wk-cong π) (var i) = refl
lam-to-comp-wk₂ (γ · x) M r K (wk-wk π) (lam M₁) = refl
lam-to-comp-wk₂ (γ · x) M r K (wk-wk π) (var i) = refl
lam-to-comp-wk₂ (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) M r K (wk-cong π) (lam M₁) = refl
lam-to-comp-wk₂ (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) M r K (wk-cong π) (var i) = refl
lam-to-comp-wk₂ (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) M r K (wk-wk π) (lam M₁) = refl
lam-to-comp-wk₂ (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) M r K (wk-wk π) (var i) = refl


lam-to-comp-comm : (γ : GCM.MEnv Γ) → (δ : GCM.MEnv Δ) → (i : Δ ∋ (X `⇒ Y)) → {π : Γ ⊇ Δ} → (MEnvExt π γ δ) → wk-comp (wk-cong π) (lam-to-comp δ (GCM.lookup i δ)) ≡ lam-to-comp γ (wk-omval π (GCM.lookup i δ))
lam-to-comp-comm γ δ i (menv-id γ₁) rewrite wk-omval-id-β {𝐖 = (GCM.lookup i γ)} = lam-to-comp-id γ i
lam-to-comp-comm (γ · 𝐕) δ i (menv-wk-omval {π = π} mx 𝐕) =
  let
    ρ : wk-trans (wk-cong (wk-wk wk-id)) (wk-cong π) ≡ (wk-cong (wk-wk π))
    ρ = wk-trans-idr-β (Wk.wk-cong (wk-trans (wk-wk wk-id) π))
    IH = lam-to-comp-comm γ δ i {π = π} mx
    eq : wk-comp (wk-cong (wk-wk wk-id)) (lam-to-comp γ (wk-omval π (GCM.lookup i δ))) ≡ lam-to-comp (γ · 𝐕) (wk-omval (Wk.wk-wk π) (GCM.lookup i δ))
    eq = lam-to-comp-wk₁ γ 𝐕 π (GCM.lookup i δ)
    goal₀ : wk-comp (wk-trans (Wk.wk-cong (wk-wk wk-id)) (Wk.wk-cong π)) (lam-to-comp δ (GCM.lookup i δ)) ≡ wk-comp (wk-cong (wk-wk wk-id)) (lam-to-comp γ (wk-omval π (GCM.lookup i δ)))
    goal₀ = cong (wk-comp (wk-cong (wk-wk wk-id))) IH
    goal : wk-comp (wk-cong (Wk.wk-wk π)) (lam-to-comp δ (GCM.lookup i δ)) ≡ lam-to-comp (γ · 𝐕) (wk-omval (Wk.wk-wk π) (GCM.lookup i δ))
    goal = trans (subst (λ x → wk-comp x (lam-to-comp δ (GCM.lookup i δ)) ≡ wk-comp (wk-cong (wk-wk wk-id)) (lam-to-comp γ (wk-omval π (GCM.lookup i δ)))) ρ goal₀) eq
  in
  goal
lam-to-comp-comm (γ ·﹝ M ╎ r ╎ K ﹞) δ i (menv-wk-jump {π = π} mx M r K) =
  let
    ρ : wk-trans (wk-cong (wk-wk wk-id)) (wk-cong π) ≡ (wk-cong (wk-wk π))
    ρ = wk-trans-idr-β (Wk.wk-cong (wk-trans (wk-wk wk-id) π))
    IH = lam-to-comp-comm γ δ i {π = π} mx
    eq = lam-to-comp-wk₂ γ M r K π (GCM.lookup i δ)
    goal₀ = cong (wk-comp (wk-cong (wk-wk wk-id))) IH
    goal = trans (subst (λ x → wk-comp x (lam-to-comp δ (GCM.lookup i δ)) ≡ wk-comp (wk-cong (wk-wk wk-id)) (lam-to-comp γ (wk-omval π (GCM.lookup i δ)))) ρ goal₀) eq
  in
  goal

lam-to-comp-lookup : (γ : GCM.MEnv Γ) → (i : Γ ∋ (X `⇒ Y)) → (lam-to-comp γ (var i)) ≡ (lam-to-comp γ (GCM.lookup i γ))
lam-to-comp-lookup ⋄ ()
lam-to-comp-lookup (γ · x) (there i) =
  let
    goal : wk-comp (Wk.wk-cong (wk-wk wk-id)) (lam-to-comp γ (var i)) ≡ lam-to-comp (γ · x) (wk-omval (wk-wk wk-id) (GCM.lookup i γ))
    goal = trans (cong (wk-comp (Wk.wk-cong (wk-wk wk-id))) (lam-to-comp-lookup γ i)) (lam-to-comp-comm (γ · x) γ i (menv-wk-omval (menv-id γ) x))
  in
  goal
lam-to-comp-lookup (γ · lam M) here = refl
lam-to-comp-lookup (γ · var i) here = refl
lam-to-comp-lookup (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) =
  let
    goal : wk-comp (Wk.wk-cong (Wk.wk-wk wk-id)) (lam-to-comp γ (var i)) ≡ lam-to-comp (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (wk-omval (Wk.wk-wk wk-id) (GCM.lookup i γ))
    goal = trans (cong (wk-comp (Wk.wk-cong (wk-wk wk-id))) (lam-to-comp-lookup γ i)) (lam-to-comp-comm (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) γ i (menv-wk-jump (menv-id γ) x x₁ x₂))
  in
  goal




merge-gc-eq : {Γ Ψ₁ Ψ₂ Δ : Ctx} {γ : GCM.MEnv Γ} {ψ₁ : GCM.MEnv Ψ₁} {ψ₂ : GCM.MEnv Ψ₂} {δ : GCM.MEnv Δ} → (DS : MEnvDiamondSplit γ ψ₁ ψ₂ δ) → (MEnvDiamondSplit.ψ-merge DS) ≡ (proj₁ (gc γ (MEnvExtSplit.p-part₂ (MEnvDiamondSplit.mid-split DS))))
merge-gc-eq {γ = ⋄} {ψ₁ = ψ₁} {ψ₂ = ψ₂} {δ = δ} record { Ψ-merge = Ψ-merge ; ψ-merge = ⋄ ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = π-part₂ ; p-part₁ = p-part₁ ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = m-part₂ } ; rhs-split = rhs-split } = refl
merge-gc-eq {γ = γ · x} {ψ₁ = ψ₁} {ψ₂ = ψ₂} {δ = δ} record { Ψ-merge = Ψ-merge ; ψ-merge = ⋄ ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = (wk-wk π-part₂) ; p-part₁ = p-part₁ ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = m-part₁ ; m-part₂ = (menv-wk-omval m-part₂ 𝐖) } ; rhs-split = rhs-split } = merge-gc-eq {γ = γ} (record { Ψ-merge = ε ; ψ-merge = ⋄ ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = π-part₂ ; p-part₁ = p-part₁ ; p-part₂ = p-part₂ ; m-part₁ = m-part₁ ; m-part₂ = m-part₂} ; rhs-split = lhs-split})
merge-gc-eq {γ = γ ·﹝ x ╎ x₁ ╎ x₂ ﹞} {ψ₁ = ψ₁} {ψ₂ = ψ₂} {δ = δ} record { Ψ-merge = Ψ-merge ; ψ-merge = ⋄ ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = (wk-wk π-part₂) ; p-part₁ = p-part₁ ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = m-part₁ ; m-part₂ = (menv-wk-jump m-part₂ M r K) } ; rhs-split = rhs-split } = merge-gc-eq {γ = γ} (record { Ψ-merge = ε ; ψ-merge = ⋄ ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = π-part₂ ; p-part₁ = p-part₁ ; p-part₂ = p-part₂ ; m-part₁ = m-part₁ ; m-part₂ = m-part₂} ; rhs-split = lhs-split})

merge-gc-eq {γ = γ · 𝐖} {ψ₁ = ψ₁} {ψ₂ = ψ₂} {δ = δ} record { Ψ-merge = Ψ-merge ; ψ-merge = (ψ-merge · 𝐖) ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = π-part₂ ; p-part₁ = p-part₁ ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = (menv-id γ₁) } ; rhs-split = rhs-split } = refl
merge-gc-eq {γ = γ · 𝐖} {ψ₁ = ψ₁} {ψ₂ = ψ₂} {δ = δ} record { Ψ-merge = Ψ-merge ; ψ-merge = (ψ-merge · 𝐕) ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = (wk-wk π-part₂) ; p-part₁ = p-part₁ ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = m-part₁ ; m-part₂ = (menv-wk-omval m-part₂ 𝐖₁) } ; rhs-split = rhs-split } = merge-gc-eq {γ = γ} (record { ψ-merge = ψ-merge · 𝐕 ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = π-part₂ ; p-part₁ = p-part₁ ; p-part₂ = p-part₂ ; m-part₁ = m-part₁ ; m-part₂ = m-part₂} ; rhs-split = lhs-split})
merge-gc-eq {γ = γ ·﹝ M ╎ p ╎ K ﹞} {ψ₁ = ψ₁} {ψ₂ = ψ₂} {δ = δ} record { Ψ-merge = Ψ-merge ; ψ-merge = (ψ-merge · 𝐕) ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = (wk-wk π-part₂) ; p-part₁ = p-part₁ ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = m-part₁ ; m-part₂ = (menv-wk-jump m-part₂ M₁ r K₁) } ; rhs-split = rhs-split } = merge-gc-eq {γ = γ} (record { ψ-merge = ψ-merge · 𝐕 ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = π-part₂ ; p-part₁ = p-part₁ ; p-part₂ = p-part₂ ; m-part₁ = m-part₁ ; m-part₂ = m-part₂} ; rhs-split = lhs-split})

merge-gc-eq {γ = γ · 𝐖} {ψ₁ = ψ₁} {ψ₂ = ψ₂} {δ = δ} record { Ψ-merge = Ψ-merge ; ψ-merge = (ψ-merge ·﹝ M ╎ p ╎ K ﹞) ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = (wk-wk π-part₂) ; p-part₁ = p-part₁ ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = m-part₁ ; m-part₂ = (menv-wk-omval m-part₂ 𝐖₁) } ; rhs-split = rhs-split } = merge-gc-eq {γ = γ} (record { ψ-merge = ψ-merge ·﹝ M ╎ p ╎ K ﹞ ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = π-part₂ ; p-part₁ = p-part₁ ; p-part₂ = p-part₂ ; m-part₁ = m-part₁ ; m-part₂ = m-part₂} ; rhs-split = lhs-split})

merge-gc-eq {γ = γ ·﹝ M ╎ p ╎ K ﹞} {ψ₁ = ψ₁} {ψ₂ = ψ₂} {δ = δ} record { Ψ-merge = Ψ-merge ; ψ-merge = (ψ-merge ·﹝ M₁ ╎ p₁ ╎ K₁ ﹞) ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = (wk-cong π-part₃) ; p-part₁ = p-part₁ ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = (menv-id γ₁) } ; rhs-split = rhs-split } = refl
merge-gc-eq {γ = γ ·﹝ M ╎ p ╎ K ﹞} {ψ₁ = ψ₁} {ψ₂ = ψ₂} {δ = δ} record { Ψ-merge = Ψ-merge ; ψ-merge = (ψ-merge ·﹝ M₁ ╎ p₁ ╎ K₁ ﹞) ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = (wk-wk π-part₂) ; p-part₁ = p-part₁ ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = m-part₁ ; m-part₂ = (menv-wk-jump m-part₂ M₂ r K₂) } ; rhs-split = rhs-split } = merge-gc-eq {γ = γ} (record { ψ-merge = ψ-merge ·﹝ M₁ ╎ p₁ ╎ K₁ ﹞ ; lhs-split = lhs-split ; mid-split = record { π-part₁ = π-part₁ ; π-part₂ = π-part₂ ; p-part₁ = p-part₁ ; p-part₂ = p-part₂ ; m-part₁ = m-part₁ ; m-part₂ = m-part₂} ; rhs-split = lhs-split})


--not used
{-
merge₁-wk : {Γ Ψ₁ Ψ₂ Δ : Ctx} → (split₁ : WkExtSplit Γ Ψ₁ Δ) → (split₂ : WkExtSplit Γ Ψ₂ Δ) → (DiamondSplit.Ψ-merge (squash split₁ split₂)) ⊇ Ψ₁
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = π-part₄ ; p-part₁ = wkext-id ; p-part₂ = wkext-id } record { π-part₁ = π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = wkext-id ; p-part₂ = wkext-id } = π-part₃
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = π-part₄ ; p-part₁ = wkext-id ; p-part₂ = wkext-id } record { π-part₁ = π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₆) } = π-part₃
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = π-part₄ ; p-part₁ = wkext-id ; p-part₂ = wkext-id } record { π-part₁ = π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = (wkext-wk p-part₅) ; p-part₂ = wkext-id } = π-part₃
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = π-part₄ ; p-part₁ = wkext-id ; p-part₂ = wkext-id } record { π-part₁ = wk-wk π₁ ; π-part₂ = wk-wk π₂ ; p-part₁ = (wkext-wk p-part₅) ; p-part₂ = (wkext-wk p-part₆) } = ql (wk-absurd wk-id (wk-trans π₁ (wk-wk π₂))) _
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = π-part₄ ; p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₄) } record { π-part₁ = π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = wkext-id ; p-part₂ = wkext-id } = π-part₃
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = π-part₄ ; p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₄) } record { π-part₁ = π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₆) } = π-part₃
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = π-part₄ ; p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₄) } record { π-part₁ = wk-wk π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = (wkext-wk p-part₅) ; p-part₂ = wkext-id } = Wk.wk-wk π-part₅
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = π-part₄ ; p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₄) } record { π-part₁ = wk-wk π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = (wkext-wk p-part₅) ; p-part₂ = (wkext-wk p-part₆) } = Wk.wk-wk π-part₅
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = π-part₄ ; p-part₁ = (wkext-wk p-part₃) ; p-part₂ = wkext-id } record { π-part₁ = π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = wkext-id ; p-part₂ = wkext-id } = π-part₄
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = π-part₄ ; p-part₁ = (wkext-wk p-part₃) ; p-part₂ = wkext-id } record { π-part₁ = π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₆) } = π-part₄
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = π-part₄ ; p-part₁ = (wkext-wk p-part₃) ; p-part₂ = wkext-id } record { π-part₁ = π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = (wkext-wk p-part₅) ; p-part₂ = wkext-id } = π-part₄
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = π-part₄ ; p-part₁ = (wkext-wk p-part₃) ; p-part₂ = wkext-id } record { π-part₁ = π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = (wkext-wk p-part₅) ; p-part₂ = (wkext-wk p-part₆) } = π-part₄
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = wk-wk π-part₄ ; p-part₁ = (wkext-wk p-part₃) ; p-part₂ = (wkext-wk p-part₄) } record { π-part₁ = π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = wkext-id ; p-part₂ = wkext-id } = Wk.wk-wk π-part₄
merge₁-wk {Ψ₁ = Ψ₁ ∙ X} record { π-part₁ = π-part₃ ; π-part₂ = π-part₄ ; p-part₁ = (wkext-wk p-part₃) ; p-part₂ = (wkext-wk p-part₄) } record { π-part₁ = π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₆) } = wk-id
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = wk-wk π-part₄ ; p-part₁ = (wkext-wk p-part₃) ; p-part₂ = (wkext-wk p-part₄) } record { π-part₁ = wk-wk π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = (wkext-wk p-part₅) ; p-part₂ = wkext-id } = Wk.wk-wk π-part₄
merge₁-wk record { π-part₁ = π-part₃ ; π-part₂ = π-part₄ ; p-part₁ = (wkext-wk p-part₃) ; p-part₂ = (wkext-wk p-part₄) } record { π-part₁ = π-part₅ ; π-part₂ = π-part₆ ; p-part₁ = (wkext-wk p-part₅) ; p-part₂ = (wkext-wk p-part₆) } =
  let
    IH = merge₁-wk record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = p-part₄ } record { p-part₁ = (wkext-wk p-part₅) ; p-part₂ = p-part₆ }
  in
  IH
-}


