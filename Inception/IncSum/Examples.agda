{-# OPTIONS --no-postfix-projections #-}

open import Inception.IncSum.Data
import Inception.IncSum.Syntax as Syntax using (Ty)
module Inception.IncSum.Examples (𝒜 : Alg) (ℛ : Syntax.Ty 𝒜) where

open import Data.Vec
open import Inception.Prelude

𝒩 : Alg
𝒩 = record { 𝒟 = ℕ ; 𝒪 = ℕ → ℕ → ℕ ; ∣_∣ = λ _+_ → 2 ; apply = (λ { _+_ (x ∷ y ∷ []) → x + y }) }

open import Inception.IncSum.Syntax 𝒩

open import Inception.IncSum.Machine 𝒩 Syntax.`𝓅 renaming (_→ᶜ_ to _→ᴹ_; exec to execᴹ ; eval to evalᴹ ; eval-jump to eval-jumpᴹ)

import Inception.IncSum.GCMachine 𝒩 Syntax.`𝓅 as GCM
open GCM renaming (_→ᶜ_ to _→ᴳ_)

open import Inception.IncSum.Simulation 𝒩 Syntax.`𝓅
open import Inception.Rewriting

open import Data.Product using (_,_)

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

ex1 : ε ⊢ᶜ (`𝓅)
ex1 = push (push (app (lam {X = `𝓅} (inc (rec (var here) (dat 1)) (return (dat 2)))) (dat 3)) (return (dat 4))) (return (dat 5))

ex2 : ε ⊢ᶜ (`𝓅)
ex2 = inc (rec (var here) (dat 1)) (push (return (var here)) (return (op _+_ ((var here) ∷ (var here) ∷ []))))

module Mexamples where

  open StarReasoning _→ᴹ_

  _ : execᴹ ex1 ≡ ( _ , datᵛ 5 , (λ ()) , push→ ◅ push→ ◅ app→ ◅ inc→ ◅ rec→ ◅ eval→ ◅ return→ ◅ eval→ ◅ return→ ◅ eval→ ◅ ε , _)
  _ = refl

  _ : execᴹ ex1 ≡ ( _ , datᵛ 5 , (λ ()) ,
           (begin     ⟨ push (push (app (lam (inc (rec (var here) (dat 1)) (return (dat 2)))) (dat 3)) (return (dat 4))) (return (dat 5)) ╎ ⋄ ╎ ◻ ⟩
           ⟶⟨ push→ ⟩ ⟨ push (app (lam (inc (rec (var here) (dat 1)) (return (dat 2)))) (dat 3)) (return (dat 4)) ╎ ⋄ ╎ < return (dat 5) ； ⋄ >∷ ◻ ⟩
           ⟶⟨ push→ ⟩ ⟨ app (lam (inc (rec (var here) (dat 1)) (return (dat 2)))) (dat 3) ╎ ⋄ ╎ < return (dat 4) ； ⋄ >∷ (< return (dat 5) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ app→ ⟩  ⟨ inc (rec (var _∋_.here) (dat 1)) (return (dat 2)) ╎ ⋄ · datᵛ 3 ╎ < return (dat 4) ； ⋄ >∷ (< return (dat 5) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ inc→ ⟩  ⟨ rec (var here) (dat 1) ╎ ⋄ · datᵛ 3 · jumpᵛ (return (dat 2)) (⋄ · datᵛ 3) (< return (dat 4) ； ⋄ >∷ (< return (dat 5) ； ⋄ >∷ ◻)) ╎ < return (dat 4) ； ⋄ >∷ (< return (dat 5) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ rec→ ⟩  ⟨ return (dat 2) ╎ ⋄ · datᵛ 3 · datᵛ 1 ╎ < return (dat 4) ； ⋄ >∷ (< return (dat 5) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ eval→ ⟩ ⟨ datᵛ 2 ╎ < return (dat 4) ； ⋄ >∷ (< return (dat 5) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ return→ ⟩ ⟨ return (dat 4) ╎ ⋄ · evalᴹ (dat 2) (⋄ · datᵛ 3 · datᵛ 1) ╎ < return (dat 5) ； ⋄ >∷ ◻ ⟩
           ⟶⟨ eval→ ⟩ ⟨ datᵛ 4 ╎ < return (dat 5) ； ⋄ >∷ ◻ ⟩
           ⟶⟨ return→ ⟩ ⟨ return (dat 5) ╎ ⋄ · evalᴹ (dat 4) (⋄ · evalᴹ (dat 2) (⋄ · datᵛ 3 · datᵛ 1)) ╎ ◻ ⟩
           ⟶⟨ eval→ ⟩ ⟨ datᵛ 5 ╎ ◻ ⟩ ∎) , _)
  _ = refl

  _ : execᴹ ex2 ≡ ( _ , datᵛ 2 , (λ ()) ,
           (begin     ⟨ inc (rec (var here) (dat 1)) (push (return (var here)) (return (op _+_ (var here ∷ var here ∷ [])))) ╎ ⋄ ╎ ◻ ⟩
           ⟶⟨ inc→ ⟩ ⟨ rec (var here) (dat 1) ╎ ⋄ · jumpᵛ (push (return (var here)) (return (op _+_ (var here ∷ var here ∷ [])))) ⋄ ◻ ╎ ◻ ⟩
           ⟶⟨ rec→ ⟩ ⟨ push (return (var here)) (return (op _+_ (var here ∷ var here ∷ []))) ╎ ⋄ · datᵛ 1 ╎ ◻ ⟩
           ⟶⟨ push→ ⟩ ⟨ return (var _∋_.here) ╎ ⋄ · datᵛ 1 ╎ < return (op _+_ (var _∋_.here ∷ var _∋_.here ∷ [])) ； ⋄ · datᵛ 1 >∷ ◻ ⟩
           ⟶⟨ eval→ ⟩ ⟨ datᵛ 1 ╎ < return (op _+_ (var _∋_.here ∷ var _∋_.here ∷ [])) ； ⋄ · datᵛ 1 >∷ ◻ ⟩
           ⟶⟨ return→ ⟩ ⟨ return (op _+_ (var _∋_.here ∷ var _∋_.here ∷ [])) ╎ ⋄ · datᵛ 1 · datᵛ 1 ╎ ◻ ⟩
           ⟶⟨ eval→ ⟩ ⟨ datᵛ 2 ╎ ◻ ⟩  ∎) , _)
  _ = refl

module Gexamples where

  open StarReasoning _→ᴳ_

  {- takes quite long to type check; TODO: find out why

  _ : execᴳ ex1 ≡ (_ , _ , (begin
                              ⟨ ⋄ ╎ push (push (app (lam (inc (rec (var here) (dat 1)) (return (dat 2)))) (dat 3)) (return (dat 4))) (return (dat 5)) ╎ wkext-id ╎ GCM.◻ ⟩
                  ⟶⟨ push→ ⟩ ⟨ ⋄ ╎ push (app (lam (inc (rec (var here) (dat 1)) (return (dat 2)))) (dat 3)) (return (dat 4)) ╎ WkExt.wkext-id ╎ < return (dat 5) ； wkext-id >∷ ◻ ⟩
                  ⟶⟨ push→ ⟩ ⟨ ⋄ ╎ app (lam (inc (rec (var here) (dat 1)) (return (dat 2)))) (dat 3) ╎ WkExt.wkext-id ╎ < return (dat 4) ； WkExt.wkext-id >∷ (< return (dat 5) ； wkext-id >∷ ◻) ⟩
                  ⟶⟨ app→ ⟩  ⟨ ⋄ · dat 3 ╎ inc (rec (var _∋_.here) (dat 1)) (return (dat 2)) ╎ WkExt.wkext-wk WkExt.wkext-id ╎ < return (dat 4) ； WkExt.wkext-id >∷ (< return (dat 5) ； WkExt.wkext-id >∷ ◻) ⟩
                  ⟶⟨ inc→ ⟩  ⟨ ⋄ · dat 3 ·﹝ return (dat 2) ╎ WkExt.wkext-wk WkExt.wkext-id ╎ < return (dat 4) ； WkExt.wkext-id >∷ (< return (dat 5) ； WkExt.wkext-id >∷ ◻) ﹞ ╎ rec (var here) (dat 1) ╎ wkext-wk (WkExt.wkext-wk WkExt.wkext-id) ╎ < return (dat 4) ； WkExt.wkext-id >∷ (< return (dat 5) ； WkExt.wkext-id >∷ ◻) ⟩
                  ⟶⟨ rec→ ⟩  ⟨ ⋄ · dat 3 · dat 1 ╎ return (dat 2) ╎ WkExt.wkext-wk (WkExt.wkext-wk WkExt.wkext-id) ╎ < return (dat 4) ； WkExt.wkext-id >∷ (< return (dat 5) ； WkExt.wkext-id >∷ ◻) ⟩
                  ⟶⟨ eval→ ⟩  ⟨_；_╎_╎_⟩ ⋄ (dat 2) WkExt.wkext-id (< return (dat 4) ； WkExt.wkext-id >∷ (< return (dat 5) ； WkExt.wkext-id >∷ ◻))
                  ⟶⟨ return→ ⟩ ⟨ ⋄ · dat 2 ╎ return (dat 4) ╎ wkext-wk wkext-id ╎ < return (dat 5) ； WkExt.wkext-id >∷ ◻ ⟩
                  ⟶⟨ eval→ ⟩ ⟨_；_╎_╎_⟩ ⋄ (dat 4) WkExt.wkext-id (< return (dat 5) ； WkExt.wkext-id >∷ ◻)
                  ⟶⟨ return→ ⟩ ⟨ ⋄ · (dat 4) ╎  return (dat 5) ╎ wkext-wk wkext-id ╎ ◻ ⟩
                  ⟶⟨ eval→ ⟩ ⟨_；_╎_╎_⟩ ⋄ (dat 5) wkext-id ◻ ∎))
  _ = refl
  -}

  _ : execᴳ ex2 ≡ (_ , _ , (begin
                         ⟨ ⋄ ╎ inc (rec (var here) (dat 1)) (push (return (var here)) (return (op _+_ (var here ∷ var here ∷ [])))) ╎ wkext-id ╎ GCM.◻ ⟩
                  ⟶⟨ inc→ ⟩ ⟨ ⋄ ·﹝ push (return (var here)) (return (op _+_ (var here ∷ var here ∷ []))) ╎ wkext-id ╎ ◻ ﹞ ╎ rec (var here) (dat 1) ╎ wkext-wk wkext-id ╎ ◻ ⟩
                  ⟶⟨ rec→ ⟩ ⟨ ⋄ · (dat 1) ╎ push (return (var here)) (return (op _+_ (var here ∷ var here ∷ []))) ╎ wkext-wk wkext-id ╎ ◻ ⟩
                  ⟶⟨ push→ ⟩ ⟨ ⋄ · dat 1 ╎ return (var here) ╎ wkext-id ╎ < return (op _+_ (var here ∷ var here ∷ [])) ； wkext-wk wkext-id >∷ ◻ ⟩
                  ⟶⟨ eval→ ⟩ GCM.⟨ ⋄ · dat 1 ； dat 1 ╎ wkext-id ╎ < return (op _+_ (var here ∷ var here ∷ [])) ； wkext-wk wkext-id >∷ ◻ ⟩
                  ⟶⟨ return→ ⟩ ⟨ ⋄ · dat 1 · dat 1 ╎ return (op _+_ (var here ∷ var here ∷ [])) ╎ wkext-wk (wkext-trans wkext-id (wkext-wk wkext-id)) ╎ ◻ ⟩
                  ⟶⟨ eval→ ⟩ GCM.⟨ ⋄ ； dat 2 ╎ wkext-id ╎ ◻ ⟩ ∎))
  _ = refl
