{-# OPTIONS --no-postfix-projections #-}

import Inception.IncSum.Syntax as Syntax using (Ty)
open import Inception.Param.Theory using (Theory)
module Inception.IncSum.Simulation (𝕋 : Theory) (ℛ : Syntax.Ty 𝕋) where

open import Inception.IncSum.Syntax 𝕋
open import Inception.Prelude
open import Inception.Rewriting

open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; cong; trans; sym)

open import Inception.IncSum.GCMachine 𝕋 ℛ as GCM renaming (_→ᶜ_ to _→ᴳ_)
open import Inception.IncSum.Machine 𝕋 ℛ as M renaming (_→ᶜ_ to _→ᴹ_)

open import Inception.IncSum.MachineProps 𝕋 ℛ as MProps

open import Inception.IncSum.GCTranslation 𝕋 ℛ

open Reduction _→ᴹ_ renaming (_~>*_ to _→ᴹ*_; Normal to Normalᴹ; Step? to Step?ᴹ)
open Reduction _→ᴳ_ renaming (_~>*_ to _→ᴳ*_; Normal to Normalᴳ; Step? to Step?ᴳ)

progress-t₁ : {σ₀ : GCM.CState} {σ₀ᴹ σᴹ : M.CState} → (MProps.WkCState (gcmcstate-to-mcstate σ₀) σ₀ᴹ) → (σ₀ᴹ →ᴹ σᴹ) → Σ[ σ ∈ GCM.CState ] (σ₀ →ᴳ σ)
progress-t₁ {σ₀ = ⟨ γ ╎ W ╎ x ╎ < x₃ ； x₄ >∷ K ⟩ᵛ} (wk-cstate-result x₁ x₂) return→ = _ , return→
progress-t₁ {σ₀ = ⟨ γ ╎ return W ╎ x ╎ K ⟩ᶜ} (wk-cstate-comp π x₁ x₂ x₃) eval→ = eval→-helper W γ x K , eval→
progress-t₁ {σ₀ = ⟨ γ ╎ push M N ╎ x ╎ K ⟩ᶜ} (wk-cstate-comp π x₁ x₂ x₃) push→ = ⟨ γ ╎ M ╎ WkExt.wkext-id ╎ < N ； x >∷ K ⟩ᶜ , push→
progress-t₁ {σ₀ = ⟨ γ ╎ inc M N ╎ x ╎ K ⟩ᶜ} (wk-cstate-comp π x₁ x₂ x₃) inc→ = _ , inc→
progress-t₁ {σ₀ = ⟨ γ ╎ rec M N ╎ x ╎ K ⟩ᶜ} (wk-cstate-comp π x₁ x₂ x₃) rec→ = GCM.eval-jump M N γ , rec→
progress-t₁ {σ₀ = ⟨ γ ╎ case V M N ╎ x ╎ K ⟩ᶜ} (wk-cstate-comp π x₁ x₂ x₃) case→ = _ , case→
progress-t₁ {σ₀ = ⟨ γ ╎ pm V M ╎ x ╎ K ⟩ᶜ} (wk-cstate-comp π x₁ x₂ x₃) pmᶜ→ = _ , pmᶜ→
progress-t₁ {σ₀ = ⟨ γ ╎ app V W ╎ x ╎ K ⟩ᶜ} (wk-cstate-comp π x₁ x₂ x₃) app→ = eval-app γ V W x K , app→

progress-t₂ : {σ₀ : GCM.CState} {σ₀ᴹ σᴹ : M.CState} → (MProps.WkCState σ₀ᴹ (gcmcstate-to-mcstate σ₀)) → (σ₀ᴹ →ᴹ σᴹ) → Σ[ σ ∈ GCM.CState ] (σ₀ →ᴳ σ)
progress-t₂ {σ₀ = ⟨ γ ╎ W ╎ x ╎ < x₃ ； x₄ >∷ K ⟩ᵛ} (wk-cstate-result x₁ x₂) return→ = _ , return→
progress-t₂ {σ₀ = ⟨ γ ╎ return W ╎ x ╎ K ⟩ᶜ} (wk-cstate-comp π x₁ x₂ x₃) eval→ = eval→-helper W γ x K , eval→
progress-t₂ {σ₀ = ⟨ γ ╎ push M N ╎ x ╎ K ⟩ᶜ} (wk-cstate-comp π x₁ x₂ x₃) push→ = ⟨ γ ╎ M ╎ WkExt.wkext-id ╎ < N ； x >∷ K ⟩ᶜ , push→
progress-t₂ {σ₀ = ⟨ γ ╎ inc M N ╎ x ╎ K ⟩ᶜ} (wk-cstate-comp π x₁ x₂ x₃) inc→ = _ , inc→
progress-t₂ {σ₀ = ⟨ γ ╎ rec M N ╎ x ╎ K ⟩ᶜ} (wk-cstate-comp π x₁ x₂ x₃) rec→ = GCM.eval-jump M N γ , rec→
progress-t₂ {σ₀ = ⟨ γ ╎ case V M N ╎ x ╎ K ⟩ᶜ} (wk-cstate-comp π x₁ x₂ x₃) case→ = _ , case→
progress-t₂ {σ₀ = ⟨ γ ╎ pm V M ╎ x ╎ K ⟩ᶜ} (wk-cstate-comp π x₁ x₂ x₃) pmᶜ→ = _ , pmᶜ→
progress-t₂ {σ₀ = ⟨ γ ╎ app V W ╎ x ╎ K ⟩ᶜ} (wk-cstate-comp π x₁ x₂ x₃) app→ = eval-app γ V W x K , app→

progress-t : {σ₀ : GCM.CState} {σ₀ᴹ σᴹ : M.CState} → (σ₀ᴹ ≈ᴹ (gcmcstate-to-mcstate σ₀)) → (σ₀ᴹ →ᴹ σᴹ) → Σ[ σ ∈ GCM.CState ] (σ₀ →ᴳ σ)
progress-t (≈ᴹ-bc (≈-wk₁ w)) s = progress-t₁ w s
progress-t (≈ᴹ-bc (≈-wk₂ w)) s = progress-t₂ w s
progress-t (≈-trans {σ₂ = σ₂} {σ₃ = σ₃} w eqv) s = progress-t {σ₀ᴹ = σ₂} eqv (proj₁ (proj₂ (mstep-eqv₀ w s)))

normal-t : {σ : GCM.CState} {σᴹ : M.CState} → Normalᴹ σᴹ → ((gcmcstate-to-mcstate σ) ≈ᴹ σᴹ) → Normalᴳ σ
normal-t {σ = σ} {σᴹ = σᴹ} n eqv s = n (proj₁ (proj₂ (mstep-eqv eqv (proj₁ (proj₂ (gcmstep-to-mstep s))))))

mutual
  execᴳ-step : {σ₀ : GCM.CState} → Step?ᴳ σ₀ → {σ₀ᴹ σᴹ : M.CState} → (σ₀ᴹ →ᴹ* σᴹ) → Σ[ σ ∈ GCM.CState ] (σ₀ →ᴳ* σ)
  execᴳ-step {σ₀ = σ₀} (done _) _ = σ₀ , ε
  execᴳ-step (next {b = σ} t) ss = let u = execᴳ-quick-rec σ ss in proj₁ u , t ◅ proj₂ u

  execᴳ-quick-rec : (σ₀ : GCM.CState) → {σ₀ᴹ σᴹ : M.CState} → (σ₀ᴹ →ᴹ* σᴹ) → Σ[ σ ∈ GCM.CState ] (σ₀ →ᴳ* σ)
  execᴳ-quick-rec σ ε = σ , ε
  execᴳ-quick-rec σ (s ◅ ss) = execᴳ-step (GCM.progress σ) ss

execᴳ-quick : (M : ε ⊢ᶜ ℛ) → Σ[ σ ∈ GCM.CState ] GCM.⟨ ⋄ ╎ M ╎ wkext-id ╎ GCM.◻ ⟩ᶜ →ᴳ* σ
execᴳ-quick M = execᴳ-quick-rec GCM.⟨ ⋄ ╎ M ╎ wkext-id ╎ GCM.◻ ⟩ᶜ (proj₁ (proj₂ (proj₂ (proj₂ (M.exec M)))))

e-lem : {σ₀ σ₁ : GCM.CState} → (σ₀ →ᴳ σ₁) → {σ₀ᴹ σ₁ᴹ σᴹ : M.CState} → (sᴹ : σ₀ᴹ →ᴹ σ₁ᴹ) → (ssᴹ : σ₁ᴹ →ᴹ* σᴹ) → proj₁ (execᴳ-quick-rec σ₀ (sᴹ ◅ ssᴹ)) ≡ proj₁ (execᴳ-quick-rec σ₁ ssᴹ)
e-lem eval→ sᴹ ssᴹ = refl
e-lem return→ sᴹ ssᴹ = refl
e-lem push→ sᴹ ssᴹ = refl
e-lem inc→ sᴹ ssᴹ = refl
e-lem rec→ sᴹ ssᴹ = refl
e-lem case→ sᴹ ssᴹ = refl
e-lem pmᶜ→ sᴹ ssᴹ = refl
e-lem app→ sᴹ ssᴹ = refl

execᴳ-correct-rec : {σ₀ : GCM.CState} {σ₀ᴹ σᴹ : M.CState} → ((gcmcstate-to-mcstate σ₀) ≈ᴹ σ₀ᴹ) → (s : σ₀ᴹ →ᴹ* σᴹ) → Σ[ σ ∈ GCM.CState ] ((σ ≡ (proj₁ (execᴳ-quick-rec σ₀ s))) × (σ₀ →ᴳ* σ) × ((gcmcstate-to-mcstate σ) ≈ᴹ σᴹ))
execᴳ-correct-rec {σ₀ = σ₀} eqv ε = σ₀ , refl , ε , eqv
execᴳ-correct-rec {σ₀ = σ₀} eqv (σ₀ᴹ→σ₁ᴹ ◅ σ₁ᴹ→*σᴹ) =
  let
    σ₀→ᴳσ₁ = proj₂ (progress-t (≈ᴹ-sym eqv) σ₀ᴹ→σ₁ᴹ)
    me = mstep-eqv (≈ᴹ-sym eqv) σ₀ᴹ→σ₁ᴹ
    eqv₁ = gcmstep-to-mstep-eqv σ₀→ᴳσ₁ (proj₁ (proj₂ me))
    IH = execᴳ-correct-rec (≈ᴹ-sym (≈ᴹ-trans (proj₂ (proj₂ me)) eqv₁)) σ₁ᴹ→*σᴹ
    a = proj₁ (proj₂ IH)
    eq : proj₁ (execᴳ-quick-rec σ₀ (σ₀ᴹ→σ₁ᴹ ◅ σ₁ᴹ→*σᴹ)) ≡ proj₁ (execᴳ-quick-rec (proj₁ (progress-t (≈ᴹ-sym eqv) σ₀ᴹ→σ₁ᴹ)) σ₁ᴹ→*σᴹ)
    eq = e-lem σ₀→ᴳσ₁ σ₀ᴹ→σ₁ᴹ σ₁ᴹ→*σᴹ
  in
  proj₁ IH , trans a (sym eq) , σ₀→ᴳσ₁ ◅ proj₁ (proj₂ (proj₂ IH)) , proj₂ (proj₂ (proj₂ IH))

execᴳ-correct :    (M : ε ⊢ᶜ ℛ)
        → Σ[ σ ∈ GCM.CState ]
          Σ[ NF ∈ Normalᴳ σ ]
          σ ≡ (proj₁ (execᴳ-quick M)) ×
          GCM.⟨ ⋄ ╎ M ╎ wkext-id ╎ GCM.◻ ⟩ᶜ →ᴳ* σ
execᴳ-correct M =
  let
    mexec = M.exec M
    t = execᴳ-correct-rec (≈ᴹ-bc (≈-wk₂ (wk-cstate-comp wk-ε refl wk-menv-ε wk-cstack-empty))) (proj₁ (proj₂ (proj₂ (proj₂ mexec))))
  in
  proj₁ t , normal-t (proj₁ (proj₂ (proj₂ mexec))) (proj₂ (proj₂ (proj₂ t))) , proj₁ (proj₂ t) , proj₁ (proj₂ (proj₂ t))

execᴳ :    (M : ε ⊢ᶜ ℛ)
        → Σ[ σ ∈ GCM.CState ]
          Σ[ NF ∈ Normalᴳ σ ]
          GCM.⟨ ⋄ ╎ M ╎ wkext-id ╎ GCM.◻ ⟩ᶜ →ᴳ* σ
execᴳ M =
  let
    exec₁ = execᴳ-quick M
    exec₂ = execᴳ-correct M
    n = proj₁ (proj₂ exec₂)
    eq = proj₁ (proj₂ (proj₂ exec₂))
  in
  proj₁ exec₁ , subst (λ x → Normalᴳ x) eq n , proj₂ exec₁

--------------------------------------------------------------------------
-- strong normalisation

private
  module RG = Reduction _→ᴳ_

gc-sim : Sim _→ᴳ_ _→ᴹ_ (λ σ σᴹ → σᴹ ≈ᴹ gcmcstate-to-mcstate σ)
simulate gc-sim eqv s =
  let
    (τ , t , e) = gcmstep-to-mstep s
    (τ₁ , t₁ , e₁) = mstep-eqv (≈ᴹ-sym eqv) t
  in
  τ₁ , t₁ , ≈ᴹ-trans (≈ᴹ-sym e₁) e

SN-theoremᴳ : (M : ε ⊢ᶜ ℛ) → RG.SN GCM.⟨ ⋄ ╎ M ╎ wkext-id ╎ GCM.◻ ⟩ᶜ
SN-theoremᴳ M = SN-sim gc-sim (≈ᴹ-bc (≈-wk₂ (wk-cstate-comp wk-ε refl wk-menv-ε wk-cstack-empty))) (M.SN-theorem M)
