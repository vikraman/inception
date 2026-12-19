{-# OPTIONS --no-postfix-projections #-}

import Inception.IncSum.Syntax as Syntax using (Ty)
open import Inception.Param.Examples
open import Inception.Param.Theory using (Theory)
module Inception.IncSum.Examples (𝕋 : Theory) (ℛ : Syntax.Ty 𝕋) where

open import Inception.Prelude

open import Inception.IncSum.Syntax CMon
open CMonLaws Ty `𝓅

open import Inception.IncSum.Machine CMon `𝓅 renaming (_→ᶜ_ to _→ᴹ_; exec to execᴹ ; eval to evalᴹ ; eval-jump to eval-jumpᴹ)

import Inception.IncSum.GCMachine CMon `𝓅 as GCM
open GCM renaming (_→ᶜ_ to _→ᴳ_)

open import Inception.IncSum.Simulation CMon `𝓅
open import Inception.Rewriting

open import Data.Product using (_,_)

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

ex1 : ε ⊢ᶜ (`𝓅)
ex1 = push (push (app (lam {X = `𝓅} (inc (rec (var here) (param (# 1))) (return (param (# 2))))) (param (# 3))) (return (param (# 4)))) (return (param (# 5)))

ex2 : ε ⊢ᶜ (`𝓅)
ex2 = inc (rec (var here) (param (# 1))) (push (return (var here)) (return (param (pvar here ⊕ pvar here))))

module Mexamples where

  open StarReasoning _→ᴹ_

  _ : execᴹ ex1 ≡ ( _ , paramᵛ (# 5) , (λ ()) , push→ ◅ push→ ◅ app→ ◅ inc→ ◅ rec→ ◅ eval→ ◅ return→ ◅ eval→ ◅ return→ ◅ eval→ ◅ ε , _)
  _ = refl

  _ : execᴹ ex1 ≡ ( _ , paramᵛ (# 5) , (λ ()) ,
           (begin     ⟨ push (push (app (lam (inc (rec (var here) (param (# 1))) (return (param (# 2))))) (param (# 3))) (return (param (# 4)))) (return (param (# 5))) ╎ ⋄ ╎ ◻ ⟩
           ⟶⟨ push→ ⟩ ⟨ push (app (lam (inc (rec (var here) (param (# 1))) (return (param (# 2))))) (param (# 3))) (return (param (# 4))) ╎ ⋄ ╎ < return (param (# 5)) ； ⋄ >∷ ◻ ⟩
           ⟶⟨ push→ ⟩ ⟨ app (lam (inc (rec (var here) (param (# 1))) (return (param (# 2))))) (param (# 3)) ╎ ⋄ ╎ < return (param (# 4)) ； ⋄ >∷ (< return (param (# 5)) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ app→ ⟩  ⟨ inc (rec (var _∋_.here) (param (# 1))) (return (param (# 2))) ╎ ⋄ · paramᵛ (# 3) ╎ < return (param (# 4)) ； ⋄ >∷ (< return (param (# 5)) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ inc→ ⟩  ⟨ rec (var here) (param (# 1)) ╎ ⋄ · paramᵛ (# 3) · jumpᵛ (return (param (# 2))) (⋄ · paramᵛ (# 3)) (< return (param (# 4)) ； ⋄ >∷ (< return (param (# 5)) ； ⋄ >∷ ◻)) ╎ < return (param (# 4)) ； ⋄ >∷ (< return (param (# 5)) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ rec→ ⟩  ⟨ return (param (# 2)) ╎ ⋄ · paramᵛ (# 3) · paramᵛ (# 1) ╎ < return (param (# 4)) ； ⋄ >∷ (< return (param (# 5)) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ eval→ ⟩ ⟨ paramᵛ (# 2) ╎ < return (param (# 4)) ； ⋄ >∷ (< return (param (# 5)) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ return→ ⟩ ⟨ return (param (# 4)) ╎ ⋄ · evalᴹ (param (# 2)) (⋄ · paramᵛ (# 3) · paramᵛ (# 1)) ╎ < return (param (# 5)) ； ⋄ >∷ ◻ ⟩
           ⟶⟨ eval→ ⟩ ⟨ paramᵛ (# 4) ╎ < return (param (# 5)) ； ⋄ >∷ ◻ ⟩
           ⟶⟨ return→ ⟩ ⟨ return (param (# 5)) ╎ ⋄ · evalᴹ (param (# 4)) (⋄ · evalᴹ (param (# 2)) (⋄ · paramᵛ (# 3) · paramᵛ (# 1))) ╎ ◻ ⟩
           ⟶⟨ eval→ ⟩ ⟨ paramᵛ (# 5) ╎ ◻ ⟩ ∎) , _)
  _ = refl

  _ : execᴹ ex2 ≡ ( _ , paramᵛ (# 1 ⊕ # 1) , (λ ()) ,
           (begin     ⟨ inc (rec (var here) (param (# 1))) (push (return (var here)) (return (param (pvar here ⊕ pvar here)))) ╎ ⋄ ╎ ◻ ⟩
           ⟶⟨ inc→ ⟩ ⟨ rec (var here) (param (# 1)) ╎ ⋄ · jumpᵛ (push (return (var here)) (return (param (pvar here ⊕ pvar here)))) ⋄ ◻ ╎ ◻ ⟩
           ⟶⟨ rec→ ⟩ ⟨ push (return (var here)) (return (param (pvar here ⊕ pvar here))) ╎ ⋄ · paramᵛ (# 1) ╎ ◻ ⟩
           ⟶⟨ push→ ⟩ ⟨ return (var _∋_.here) ╎ ⋄ · paramᵛ (# 1) ╎ < return (param (pvar here ⊕ pvar here)) ； ⋄ · paramᵛ (# 1) >∷ ◻ ⟩
           ⟶⟨ eval→ ⟩ ⟨ paramᵛ (# 1) ╎ < return (param (pvar here ⊕ pvar here)) ； ⋄ · paramᵛ (# 1) >∷ ◻ ⟩
           ⟶⟨ return→ ⟩ ⟨ return (param (pvar here ⊕ pvar here)) ╎ ⋄ · paramᵛ (# 1) · paramᵛ (# 1) ╎ ◻ ⟩
           ⟶⟨ eval→ ⟩ ⟨ paramᵛ (# 1 ⊕ # 1) ╎ ◻ ⟩  ∎) , _)
  _ = refl

module Gexamples where

  open StarReasoning _→ᴳ_

  {- takes quite long to type check; TODO: find out why

  _ : execᴳ ex1 ≡ (_ , _ , (begin
                              ⟨ ⋄ ╎ push (push (app (lam (inc (rec (var here) (param (# 1))) (return (param (# 2))))) (param (# 3))) (return (param (# 4)))) (return (param (# 5))) ╎ wkext-id ╎ GCM.◻ ⟩
                  ⟶⟨ push→ ⟩ ⟨ ⋄ ╎ push (app (lam (inc (rec (var here) (param (# 1))) (return (param (# 2))))) (param (# 3))) (return (param (# 4))) ╎ WkExt.wkext-id ╎ < return (param (# 5)) ； wkext-id >∷ ◻ ⟩
                  ⟶⟨ push→ ⟩ ⟨ ⋄ ╎ app (lam (inc (rec (var here) (param (# 1))) (return (param (# 2))))) (param (# 3)) ╎ WkExt.wkext-id ╎ < return (param (# 4)) ； WkExt.wkext-id >∷ (< return (param (# 5)) ； wkext-id >∷ ◻) ⟩
                  ⟶⟨ app→ ⟩  ⟨ ⋄ · param (# 3) ╎ inc (rec (var _∋_.here) (param (# 1))) (return (param (# 2))) ╎ WkExt.wkext-wk WkExt.wkext-id ╎ < return (param (# 4)) ； WkExt.wkext-id >∷ (< return (param (# 5)) ； WkExt.wkext-id >∷ ◻) ⟩
                  ⟶⟨ inc→ ⟩  ⟨ ⋄ · param (# 3) ·﹝ return (param (# 2)) ╎ WkExt.wkext-wk WkExt.wkext-id ╎ < return (param (# 4)) ； WkExt.wkext-id >∷ (< return (param (# 5)) ； WkExt.wkext-id >∷ ◻) ﹞ ╎ rec (var here) (param (# 1)) ╎ wkext-wk (WkExt.wkext-wk WkExt.wkext-id) ╎ < return (param (# 4)) ； WkExt.wkext-id >∷ (< return (param (# 5)) ； WkExt.wkext-id >∷ ◻) ⟩
                  ⟶⟨ rec→ ⟩  ⟨ ⋄ · param (# 3) · param (# 1) ╎ return (param (# 2)) ╎ WkExt.wkext-wk (WkExt.wkext-wk WkExt.wkext-id) ╎ < return (param (# 4)) ； WkExt.wkext-id >∷ (< return (param (# 5)) ； WkExt.wkext-id >∷ ◻) ⟩
                  ⟶⟨ eval→ ⟩  ⟨_；_╎_╎_⟩ ⋄ (param (# 2)) WkExt.wkext-id (< return (param (# 4)) ； WkExt.wkext-id >∷ (< return (param (# 5)) ； WkExt.wkext-id >∷ ◻))
                  ⟶⟨ return→ ⟩ ⟨ ⋄ · param (# 2) ╎ return (param (# 4)) ╎ wkext-wk wkext-id ╎ < return (param (# 5)) ； WkExt.wkext-id >∷ ◻ ⟩
                  ⟶⟨ eval→ ⟩ ⟨_；_╎_╎_⟩ ⋄ (param (# 4)) WkExt.wkext-id (< return (param (# 5)) ； WkExt.wkext-id >∷ ◻)
                  ⟶⟨ return→ ⟩ ⟨ ⋄ · (param (# 4)) ╎  return (param (# 5)) ╎ wkext-wk wkext-id ╎ ◻ ⟩
                  ⟶⟨ eval→ ⟩ ⟨_；_╎_╎_⟩ ⋄ (param (# 5)) wkext-id ◻ ∎))
  _ = refl
  -}

  _ : execᴳ ex2 ≡ (_ , _ , (begin
                         ⟨ ⋄ ╎ inc (rec (var here) (param (# 1))) (push (return (var here)) (return (param (pvar here ⊕ pvar here)))) ╎ wkext-id ╎ GCM.◻ ⟩
                  ⟶⟨ inc→ ⟩ ⟨ ⋄ ·﹝ push (return (var here)) (return (param (pvar here ⊕ pvar here))) ╎ wkext-id ╎ ◻ ﹞ ╎ rec (var here) (param (# 1)) ╎ wkext-wk wkext-id ╎ ◻ ⟩
                  ⟶⟨ rec→ ⟩ ⟨ ⋄ · (param (# 1)) ╎ push (return (var here)) (return (param (pvar here ⊕ pvar here))) ╎ wkext-wk wkext-id ╎ ◻ ⟩
                  ⟶⟨ push→ ⟩ ⟨ ⋄ · param (# 1) ╎ return (var here) ╎ wkext-id ╎ < return (param (pvar here ⊕ pvar here)) ； wkext-wk wkext-id >∷ ◻ ⟩
                  ⟶⟨ eval→ ⟩ GCM.⟨ ⋄ · param (# 1) ； param (# 1) ╎ wkext-id ╎ < return (param (pvar here ⊕ pvar here)) ； wkext-wk wkext-id >∷ ◻ ⟩
                  ⟶⟨ return→ ⟩ ⟨ ⋄ · param (# 1) · param (# 1) ╎ return (param (pvar here ⊕ pvar here)) ╎ wkext-wk (wkext-trans wkext-id (wkext-wk wkext-id)) ╎ ◻ ⟩
                  ⟶⟨ eval→ ⟩ GCM.⟨ ⋄ ； param (# 1 ⊕ # 1) ╎ wkext-id ╎ ◻ ⟩ ∎))
  _ = refl
