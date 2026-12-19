{-# OPTIONS --no-postfix-projections #-}

module Inception.IncSum.Examples.Traces where

open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Inception.Param.Examples
open import Inception.Prelude
open import Inception.Rewriting
open import Relation.Nullary using (¬_)

data Event : Set where
  login read write : Event

open import Inception.IncSum.Syntax (Mon Event)
open MonLaws Event Ty `𝓅

import Inception.IncSum.GCMachine (Mon Event) `𝓅 as GCM
open import Inception.IncSum.Machine (Mon Event) `𝓅 renaming (exec to execᴹ)
open import Inception.IncSum.Semantics (Mon Event) (List-model Event) ⊥ using (⟦_⟧)
open import Inception.IncSum.Simulation (Mon Event) `𝓅 using (execᴳ)
import Inception.Param.Sem Ty `𝓅 (Mon Event) ⟦_⟧ (List-model Event) (λ x → x) as PSem

tag : Event → (Γ ∙ `ℓ ∙ `𝓅) ⊢ᶜ `𝓅
tag e = rec (var 1) (param (pvar 0 ⧺ emitᵖ e))

trace : ε ⊢ᶜ `𝓅
trace = inc (inc (inc (rec (var 0) (param (emitᵖ login))) (tag read)) (tag write)) (return (var 0))

_ : proj₁ (proj₂ (execᴹ trace)) ≡ paramᵛ ((emitᵖ login ⧺ emitᵖ read) ⧺ emitᵖ write)
_ = refl

_ : proj₁ (execᴳ trace) ≡ GCM.⟨ GCM.⋄ ； GCM.param ((emitᵖ login ⧺ emitᵖ read) ⧺ emitᵖ write) ╎ wkext-id ╎ GCM.◻ ⟩
_ = refl

_ : PSem.⟦ unparam (proj₁ (proj₂ (execᴹ trace))) ⟧ᵖ tt ≡ login ∷ read ∷ write ∷ []
_ = refl

reassoc : ε ⊢ᵖ (emitᵖ login ⧺ emitᵖ read) ⧺ emitᵖ write ≈ emitᵖ login ⧺ (emitᵖ read ⧺ emitᵖ write)
reassoc = ⧺-assoc _ _ _

no-reorder : ¬ (ε ⊢ᵖ emitᵖ read ⧺ emitᵖ write ≈ emitᵖ write ⧺ emitᵖ read)
no-reorder p with PSem.≈ᵖ-sound p tt
... | ()
