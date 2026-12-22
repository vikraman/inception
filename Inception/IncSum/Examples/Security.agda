{-# OPTIONS --no-postfix-projections #-}

module Inception.IncSum.Examples.Security where

open import Data.Bool using (Bool; false; true)
open import Data.Empty using (⊥)
open import Data.Nat using (ℕ)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Inception.IncSum.Equations
open import Inception.Param.Examples
open import Inception.Prelude
open import Inception.Rewriting
open import Relation.Nullary using (¬_)

data Clearance : Set where
  unclassified confidential secret : Clearance

rank : Clearance → ℕ
rank unclassified = 0
rank confidential = 1
rank secret       = 2

reversed : Clearance → Bool
reversed unclassified = true
reversed confidential = false
reversed secret       = false

open import Inception.IncSum.Syntax (JSL Clearance)
open JSLLaws Clearance Ty `𝓅
open JSLExamples Clearance

import Inception.IncSum.GCMachine (JSL Clearance) `𝓅 as GCM
open import Inception.IncSum.Machine (JSL Clearance) `𝓅 renaming (exec to execᴹ)
open import Inception.IncSum.Simulation (JSL Clearance) `𝓅 using (execᴳ)

private
  module Rank where
    open import Inception.IncSum.Semantics (JSL Clearance) (ℕ-max-model rank) ⊥ using (⟦_⟧)
    open import Inception.Param.Sem Ty `𝓅 (JSL Clearance) ⟦_⟧ (ℕ-max-model rank) (λ x → x) public

  module Reversed where
    open import Inception.IncSum.Semantics (JSL Clearance) (Bool-model reversed) ⊥ using (⟦_⟧)
    open import Inception.Param.Sem Ty `𝓅 (JSL Clearance) ⟦_⟧ (Bool-model reversed) (λ x → x) public

guard : Clearance → (Γ ∙ `ℓ ∙ `𝓅) ⊢ᶜ `𝓅
guard l = rec (var 1) (param (pvar 0 ⋎ lvlᵖ l))

alert : ε ⊢ᶜ `𝓅
alert = inc (inc (inc (rec (var 0) (param (lvlᵖ unclassified))) (guard confidential)) (guard confidential)) (return (var 0))

_ : proj₁ (proj₂ (execᴹ alert)) ≡ paramᵛ ((lvlᵖ unclassified ⋎ lvlᵖ confidential) ⋎ lvlᵖ confidential)
_ = refl

_ : proj₁ (execᴳ alert) ≡ GCM.⟨ GCM.⋄ ； GCM.param ((lvlᵖ unclassified ⋎ lvlᵖ confidential) ⋎ lvlᵖ confidential) ╎ wkext-id ╎ GCM.◻ ⟩
_ = refl

_ : Rank.⟦ unparam (proj₁ (proj₂ (execᴹ alert))) ⟧ᵖ tt ≡ rank confidential
_ = refl

alert₁ : ε ⊢ᶜ `𝓅
alert₁ = inc (inc (rec (var 0) (param (lvlᵖ unclassified))) (guard confidential)) (return (var 0))

collapse : ε ⊢ᶜ alert ≈ alert₁ ∶ `𝓅
collapse = inc-cong (fwd-fwd-idem (rec (var 0) (param (lvlᵖ unclassified))) (var 0) (lvlᵖ confidential)) ≈-refl

_ : Rank.⟦ lvlᵖ {Γ = ε} unclassified ⋎ lvlᵖ confidential ⟧ᵖ tt ≡ Rank.⟦ lvlᵖ {Γ = ε} confidential ⟧ᵖ tt
_ = refl

order-unknown : ¬ (ε ⊢ᵖ lvlᵖ unclassified ⋎ lvlᵖ confidential ≈ lvlᵖ confidential)
order-unknown p with Reversed.≈ᵖ-sound p tt
... | ()
