open import Inception.Param.Theory using (Theory; Model)

module Inception.Param.Sem (Ty : Set) (𝓅 : Ty) (𝕋 : Theory) (⟦_⟧ : Ty → Set) (𝔐 : Model 𝕋) (⟦𝓅⟧→𝒟 : ⟦ 𝓅 ⟧ → Model.𝒟 𝔐) where

open import Data.Fin using (Fin)
open import Data.Nat using (ℕ)
open import Data.Vec using (Vec; []; _∷_)
open import Inception.Ctx Ty
open import Inception.Param Ty 𝓅 𝕋
import Inception.Param.Theory as Th
open import Inception.Prelude

open Theory 𝕋
open Model 𝔐
open Sem ⟦_⟧

private
  variable
    n : ℕ

--------------------------------------------------------------------------
-- interpretation

mutual
  ⟦_⟧ᵖ : Γ ⊢ᵖ → ⟦ Γ ⟧ˣ → 𝒟
  ⟦ pvar i ⟧ᵖ   = ⟦ i ⟧ᵐ ； ⟦𝓅⟧→𝒟
  ⟦ pop o ts ⟧ᵖ = ⟦ ts ⟧ᵖˢ ； ⟦ o ⟧ᵒ

  ⟦_⟧ᵖˢ : Vec (Γ ⊢ᵖ) n → ⟦ Γ ⟧ˣ → Vec 𝒟 n
  ⟦ [] ⟧ᵖˢ γ     = []
  ⟦ t ∷ ts ⟧ᵖˢ γ = ⟦ t ⟧ᵖ γ ∷ ⟦ ts ⟧ᵖˢ γ

--------------------------------------------------------------------------
-- coherences

mutual
  wk-p-coh : (π : Γ ⊇ Δ) (t : Δ ⊢ᵖ) (γ : ⟦ Γ ⟧ˣ) → ⟦ wk-p π t ⟧ᵖ γ ≡ ⟦ t ⟧ᵖ (⟦ π ⟧ʷ γ)
  wk-p-coh π (pvar i) γ   = cong ⟦𝓅⟧→𝒟 (happly (wk-mem-coh π i) γ)
  wk-p-coh π (pop o ts) γ = cong ⟦ o ⟧ᵒ (wk-ps-coh π ts γ)

  wk-ps-coh : (π : Γ ⊇ Δ) (ts : Vec (Δ ⊢ᵖ) n) (γ : ⟦ Γ ⟧ˣ) → ⟦ wk-ps π ts ⟧ᵖˢ γ ≡ ⟦ ts ⟧ᵖˢ (⟦ π ⟧ʷ γ)
  wk-ps-coh π [] γ       = refl
  wk-ps-coh π (t ∷ ts) γ = cong₂ _∷_ (wk-p-coh π t γ) (wk-ps-coh π ts γ)

module _ {P : Ty → Set} (f : P 𝓅 → Γ ⊢ᵖ) (θ : Sub P Δ) (s : ⟦ Γ ⟧ˣ → ⟦ Δ ⟧ˣ)
         (h : (i : Δ ∋ 𝓅) (γ : ⟦ Γ ⟧ˣ) → ⟦ f (sub-mem θ i) ⟧ᵖ γ ≡ ⟦𝓅⟧→𝒟 (⟦ i ⟧ᵐ (s γ))) where

  mutual
    sub-p-coh : (t : Δ ⊢ᵖ) (γ : ⟦ Γ ⟧ˣ) → ⟦ sub-p f θ t ⟧ᵖ γ ≡ ⟦ t ⟧ᵖ (s γ)
    sub-p-coh (pvar i) γ   = h i γ
    sub-p-coh (pop o ts) γ = cong ⟦ o ⟧ᵒ (sub-ps-coh ts γ)

    sub-ps-coh : (ts : Vec (Δ ⊢ᵖ) n) (γ : ⟦ Γ ⟧ˣ) → ⟦ sub-ps f θ ts ⟧ᵖˢ γ ≡ ⟦ ts ⟧ᵖˢ (s γ)
    sub-ps-coh [] γ       = refl
    sub-ps-coh (t ∷ ts) γ = cong₂ _∷_ (sub-p-coh t γ) (sub-ps-coh ts γ)

--------------------------------------------------------------------------
-- soundness

module _ (σ : Sub (λ _ → Γ ⊢ᵖ) (𝓅ⁿ n)) (γ : ⟦ Γ ⟧ˣ) where

  mutual
    sub-term-coh : (l : Th.Term sig n) → ⟦ sub-term σ l ⟧ᵖ γ ≡ Th.⟦_⟧ᵗ interp l (λ k → ⟦ sub-mem σ (fin-mem k) ⟧ᵖ γ)
    sub-term-coh (Th.var k)    = refl
    sub-term-coh (Th.pop o ts) = cong ⟦ o ⟧ᵒ (sub-terms-coh ts)

    sub-terms-coh : {m : ℕ} (ts : Vec (Th.Term sig n) m) → ⟦ sub-ps (λ w → w) σ (embs ts) ⟧ᵖˢ γ ≡ Th.⟦_⟧ᵗˢ interp ts (λ k → ⟦ sub-mem σ (fin-mem k) ⟧ᵖ γ)
    sub-terms-coh []       = refl
    sub-terms-coh (t ∷ ts) = cong₂ _∷_ (sub-term-coh t) (sub-terms-coh ts)

mutual
  ≈ᵖ-sound : {t u : Γ ⊢ᵖ} → Γ ⊢ᵖ t ≈ u → (γ : ⟦ Γ ⟧ˣ) → ⟦ t ⟧ᵖ γ ≡ ⟦ u ⟧ᵖ γ
  ≈ᵖ-sound ≈ᵖ-refl γ         = refl
  ≈ᵖ-sound (≈ᵖ-sym p) γ      = sym (≈ᵖ-sound p γ)
  ≈ᵖ-sound (≈ᵖ-trans p q) γ  = trans (≈ᵖ-sound p γ) (≈ᵖ-sound q γ)
  ≈ᵖ-sound (pop-cong o ps) γ = cong ⟦ o ⟧ᵒ (≈ᵖˢ-sound ps γ)
  ≈ᵖ-sound (ax e σ) γ        = trans (sub-term-coh σ γ (lhs e)) (trans (sat e _) (sym (sub-term-coh σ γ (rhs e))))

  ≈ᵖˢ-sound : {ts us : Vec (Γ ⊢ᵖ) n} → Γ ⊢ᵖˢ ts ≈ us → (γ : ⟦ Γ ⟧ˣ) → ⟦ ts ⟧ᵖˢ γ ≡ ⟦ us ⟧ᵖˢ γ
  ≈ᵖˢ-sound []-cong γ      = refl
  ≈ᵖˢ-sound (∷-cong p q) γ = cong₂ _∷_ (≈ᵖ-sound p γ) (≈ᵖˢ-sound q γ)
