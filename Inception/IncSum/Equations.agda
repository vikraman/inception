module Inception.IncSum.Equations where

open import Inception.Param.Examples
open import Inception.Param.Theory using (Theory)
open import Inception.Prelude

--------------------------------------------------------------------------
-- derived laws for any parameter theory

module Generic (𝕋 : Theory) where

  open import Inception.IncSum.Syntax 𝕋

  case-const : (V : Γ ⊢ᵛ X `+ Y) (M : Γ ⊢ᶜ Z)
             → Γ ⊢ᶜ case V (wk-comp (wk-wk wk-id) M) (wk-comp (wk-wk wk-id) M) ≈ M ∶ Z
  case-const V M = ≈-sym (case-eta V (wk-comp (wk-wk wk-id) M))

--------------------------------------------------------------------------
-- using commutative monoid laws

module CMonExamples where

  open import Inception.IncSum.Syntax CMon
  open CMonLaws Ty `𝓅
  open Generic CMon

  fwd-unit : (M : (Γ ∙ `ℓ) ⊢ᶜ X) (V : Γ ⊢ᵛ `ℓ)
           → Γ ⊢ᶜ inc M (rec (wk V) (param (pvar here ⊕ # 0))) ≈ sub-comp (sub-ex sub-id V) M ∶ X
  fwd-unit M V =
    ≈-trans (inc-cong ≈-refl (rec-cong ≈-refl (≈-trans (param-cong (⊕-unitr (pvar here))) (param-var here))))
            (inc-ext M V)

  case-merge : (b : Γ ⊢ᵛ X `+ Y) (x y : Γ ∋ `𝓅) (N : (Γ ∙ `𝓅) ⊢ᶜ Z)
             → Γ ⊢ᶜ inc (case (wk b) (rec (var (there here)) (param (wk-p (wk-wk (wk-wk wk-id)) (pvar x ⊕ pvar y))))
                                     (rec (var (there here)) (param (wk-p (wk-wk (wk-wk wk-id)) (pvar y ⊕ pvar x))))) N
                  ≈ sub-comp (sub-ex sub-id (param (pvar x ⊕ pvar y))) N ∶ Z
  case-merge b x y N =
    ≈-trans (inc-cong (case-cong ≈-refl ≈-refl (rec-cong ≈-refl (param-cong (⊕-comm _ _)))) ≈-refl)
    (≈-trans (inc-cong (case-const (wk b) (rec (var here) (param (wk-p (wk-wk wk-id) (pvar x ⊕ pvar y))))) ≈-refl)
             (inc-subst N (param (pvar x ⊕ pvar y))))

  fwd-fwd : (M : (Γ ∙ `ℓ) ⊢ᶜ X) (V : Γ ⊢ᵛ `ℓ) (c d : Γ ⊢ᵖ)
          → Γ ⊢ᶜ inc (inc (wk-comp (wk-cong (wk-wk wk-id)) M) (rec (var (there here)) (param (pvar here ⊕ wk-p (wk-wk (wk-wk wk-id)) c))))
                     (rec (wk V) (param (pvar here ⊕ wk-p (wk-wk wk-id) d)))
               ≈ inc M (rec (wk V) (param (pvar here ⊕ wk-p (wk-wk wk-id) (c ⊕ d)))) ∶ X
  fwd-fwd M V c d =
    ≈-trans (inc-assoc _ _ _)
            (inc-cong (subst (λ L → _ ⊢ᶜ inc L H ≈ M ∶ _) (sym (sub-comp-ren-β (wk-wk wk-id) M)) (inc-weak M H))
                      (≈-trans (inc-subst _ (param (pvar here ⊕ wk-p (wk-wk wk-id) c)))
                               (rec-cong ≈-refl (param-cong (⊕-assoc _ _ _)))))
    where
    H = wk-comp (wk-cong (wk-wk wk-id)) (rec (wk V) (param (pvar here ⊕ wk-p (wk-wk wk-id) d)))

  module _ (R : Set) where

    open import Inception.IncSum.Semantics CMon ℕ-model R using (⟦_⟧ᶜ; eqComp)

    fwd-unit-sem : (M : (Γ ∙ `ℓ) ⊢ᶜ X) (V : Γ ⊢ᵛ `ℓ)
                 → ⟦ inc M (rec (wk V) (param (pvar here ⊕ # 0))) ⟧ᶜ ≡ ⟦ sub-comp (sub-ex sub-id V) M ⟧ᶜ
    fwd-unit-sem M V = eqComp (fwd-unit M V)

    case-merge-sem : (b : Γ ⊢ᵛ X `+ Y) (x y : Γ ∋ `𝓅) (N : (Γ ∙ `𝓅) ⊢ᶜ Z)
                   → ⟦ inc (case (wk b) (rec (var (there here)) (param (wk-p (wk-wk (wk-wk wk-id)) (pvar x ⊕ pvar y))))
                                        (rec (var (there here)) (param (wk-p (wk-wk (wk-wk wk-id)) (pvar y ⊕ pvar x))))) N ⟧ᶜ
                     ≡ ⟦ sub-comp (sub-ex sub-id (param (pvar x ⊕ pvar y))) N ⟧ᶜ
    case-merge-sem b x y N = eqComp (case-merge b x y N)

--------------------------------------------------------------------------
-- using join-semilattice laws

module JSLExamples (G : Set) where

  open import Inception.IncSum.Syntax (JSL G)
  open JSLLaws G Ty `𝓅

  raise-idem : (V : Γ ⊢ᵛ `ℓ) (t : Γ ⊢ᵖ) → Γ ⊢ᶜ rec V (param (t ⋎ t)) ≈ rec V (param t) ∶ X
  raise-idem V t = rec-cong ≈-refl (param-cong (⋎-idem t))

  fwd-fwd-idem : (M : (Γ ∙ `ℓ) ⊢ᶜ X) (V : Γ ⊢ᵛ `ℓ) (e : Γ ⊢ᵖ)
               → Γ ⊢ᶜ inc (inc (wk-comp (wk-cong (wk-wk wk-id)) M) (rec (var (there here)) (param (pvar here ⋎ wk-p (wk-wk (wk-wk wk-id)) e))))
                          (rec (wk V) (param (pvar here ⋎ wk-p (wk-wk wk-id) e)))
                    ≈ inc M (rec (wk V) (param (pvar here ⋎ wk-p (wk-wk wk-id) e))) ∶ X
  fwd-fwd-idem M V e =
    ≈-trans (inc-assoc _ _ _)
            (inc-cong (subst (λ L → _ ⊢ᶜ inc L H ≈ M ∶ _) (sym (sub-comp-ren-β (wk-wk wk-id) M)) (inc-weak M H))
                      (≈-trans (inc-subst _ (param (pvar here ⋎ wk-p (wk-wk wk-id) e)))
                               (rec-cong ≈-refl (param-cong (≈ᵖ-trans (⋎-assoc _ _ _) (pop-cong join (∷-cong ≈ᵖ-refl (∷-cong (⋎-idem _) []-cong))))))))
    where
    H = wk-comp (wk-cong (wk-wk wk-id)) (rec (wk V) (param (pvar here ⋎ wk-p (wk-wk wk-id) e)))
