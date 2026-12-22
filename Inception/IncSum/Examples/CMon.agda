{-# OPTIONS --no-postfix-projections #-}

import Inception.IncSum.Syntax as Syntax using (Ty)
open import Inception.Param.Examples
open import Inception.Param.Theory using (Theory; Model)
module Inception.IncSum.Examples.CMon (𝕋 : Theory) (ℛ : Syntax.Ty 𝕋) where

open import Data.Nat using (ℕ)
open import Inception.Prelude

open import Inception.IncSum.Syntax CMon
open CMonLaws Ty `𝓅

open import Inception.IncSum.Machine CMon `𝓅 renaming (_→ᶜ_ to _→ᴹ_; exec to execᴹ ; eval to evalᴹ ; eval-jump to eval-jumpᴹ)

import Inception.IncSum.GCMachine CMon `𝓅 as GCM
open GCM renaming (_→ᶜ_ to _→ᴳ_)

open import Inception.IncSum.Simulation CMon `𝓅
open import Inception.Rewriting

open import Data.Product using (_,_; proj₁; proj₂)

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Data.Empty using (⊥)
open import Data.Unit using (tt)
open import Inception.IncSum.Semantics CMon ℕ-model ⊥ using (⟦_⟧)
import Inception.IncSum.Semantics as Semantics
import Inception.Param.Sem Ty `𝓅 CMon ⟦_⟧ ℕ-model (λ x → x) as PSem

ex1 : ε ⊢ᶜ (`𝓅)
ex1 = push (push (app (lam {X = `𝓅} (inc (rec (var 0) (param (# 1))) (return (param (# 2))))) (param (# 3))) (return (param (# 4)))) (return (param (# 5)))

ex2 : ε ⊢ᶜ (`𝓅)
ex2 = inc (rec (var 0) (param (# 1))) (push (return (var 0)) (return (param (pvar 0 ⊕ pvar 0))))

ex3 : ε ⊢ᶜ `𝓅
ex3 = case (inr {X = `𝟙} (param (# 3))) (return (param (# 1))) (return (param (pvar 0 ⊕ pvar 0)))

ex4 : ε ⊢ᶜ `𝓅
ex4 = push (inc (rec (var 0) (param (# 2))) (return (inl {Y = `𝟙} (var 0)))) (case (var 0) (return (param (pvar 0 ⊕ # 1))) (return (param (# 0))))

ex5 ex6 : ε ⊢ᶜ `𝓅
ex5 = inc (rec (var 0) (param (# 2))) (return (param (pvar 0 ⊕ # 1)))
ex6 = inc (rec (var 0) (param (# 2))) (return (param (# 1 ⊕ pvar 0)))

module Mexamples where

  open StarReasoning _→ᴹ_

  _ : execᴹ ex1 ≡ ( _ , paramᵛ (# 5) , (λ ()) , push→ ◅ push→ ◅ app→ ◅ inc→ ◅ rec→ ◅ eval→ ◅ return→ ◅ eval→ ◅ return→ ◅ eval→ ◅ ε , _)
  _ = refl

  _ : execᴹ ex1 ≡ ( _ , paramᵛ (# 5) , (λ ()) ,
           (begin     ⟨ push (push (app (lam (inc (rec (var 0) (param (# 1))) (return (param (# 2))))) (param (# 3))) (return (param (# 4)))) (return (param (# 5))) ╎ ⋄ ╎ ◻ ⟩
           ⟶⟨ push→ ⟩ ⟨ push (app (lam (inc (rec (var 0) (param (# 1))) (return (param (# 2))))) (param (# 3))) (return (param (# 4))) ╎ ⋄ ╎ < return (param (# 5)) ； ⋄ >∷ ◻ ⟩
           ⟶⟨ push→ ⟩ ⟨ app (lam (inc (rec (var 0) (param (# 1))) (return (param (# 2))))) (param (# 3)) ╎ ⋄ ╎ < return (param (# 4)) ； ⋄ >∷ (< return (param (# 5)) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ app→ ⟩  ⟨ inc (rec (var 0) (param (# 1))) (return (param (# 2))) ╎ ⋄ · paramᵛ (# 3) ╎ < return (param (# 4)) ； ⋄ >∷ (< return (param (# 5)) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ inc→ ⟩  ⟨ rec (var 0) (param (# 1)) ╎ ⋄ · paramᵛ (# 3) · jumpᵛ (return (param (# 2))) (⋄ · paramᵛ (# 3)) (< return (param (# 4)) ； ⋄ >∷ (< return (param (# 5)) ； ⋄ >∷ ◻)) ╎ < return (param (# 4)) ； ⋄ >∷ (< return (param (# 5)) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ rec→ ⟩  ⟨ return (param (# 2)) ╎ ⋄ · paramᵛ (# 3) · paramᵛ (# 1) ╎ < return (param (# 4)) ； ⋄ >∷ (< return (param (# 5)) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ eval→ ⟩ ⟨ paramᵛ (# 2) ╎ < return (param (# 4)) ； ⋄ >∷ (< return (param (# 5)) ； ⋄ >∷ ◻) ⟩
           ⟶⟨ return→ ⟩ ⟨ return (param (# 4)) ╎ ⋄ · evalᴹ (param (# 2)) (⋄ · paramᵛ (# 3) · paramᵛ (# 1)) ╎ < return (param (# 5)) ； ⋄ >∷ ◻ ⟩
           ⟶⟨ eval→ ⟩ ⟨ paramᵛ (# 4) ╎ < return (param (# 5)) ； ⋄ >∷ ◻ ⟩
           ⟶⟨ return→ ⟩ ⟨ return (param (# 5)) ╎ ⋄ · evalᴹ (param (# 4)) (⋄ · evalᴹ (param (# 2)) (⋄ · paramᵛ (# 3) · paramᵛ (# 1))) ╎ ◻ ⟩
           ⟶⟨ eval→ ⟩ ⟨ paramᵛ (# 5) ╎ ◻ ⟩ ∎) , _)
  _ = refl

  _ : execᴹ ex2 ≡ ( _ , paramᵛ (# 1 ⊕ # 1) , (λ ()) ,
           (begin     ⟨ inc (rec (var 0) (param (# 1))) (push (return (var 0)) (return (param (pvar 0 ⊕ pvar 0)))) ╎ ⋄ ╎ ◻ ⟩
           ⟶⟨ inc→ ⟩ ⟨ rec (var 0) (param (# 1)) ╎ ⋄ · jumpᵛ (push (return (var 0)) (return (param (pvar 0 ⊕ pvar 0)))) ⋄ ◻ ╎ ◻ ⟩
           ⟶⟨ rec→ ⟩ ⟨ push (return (var 0)) (return (param (pvar 0 ⊕ pvar 0))) ╎ ⋄ · paramᵛ (# 1) ╎ ◻ ⟩
           ⟶⟨ push→ ⟩ ⟨ return (var 0) ╎ ⋄ · paramᵛ (# 1) ╎ < return (param (pvar 0 ⊕ pvar 0)) ； ⋄ · paramᵛ (# 1) >∷ ◻ ⟩
           ⟶⟨ eval→ ⟩ ⟨ paramᵛ (# 1) ╎ < return (param (pvar 0 ⊕ pvar 0)) ； ⋄ · paramᵛ (# 1) >∷ ◻ ⟩
           ⟶⟨ return→ ⟩ ⟨ return (param (pvar 0 ⊕ pvar 0)) ╎ ⋄ · paramᵛ (# 1) · paramᵛ (# 1) ╎ ◻ ⟩
           ⟶⟨ eval→ ⟩ ⟨ paramᵛ (# 1 ⊕ # 1) ╎ ◻ ⟩  ∎) , _)
  _ = refl

  _ : proj₁ (proj₂ (execᴹ ex3)) ≡ paramᵛ (# 3 ⊕ # 3)
  _ = refl

  _ : proj₁ (proj₂ (execᴹ ex4)) ≡ paramᵛ (# 2 ⊕ # 1)
  _ = refl

  _ : PSem.⟦ unparam (proj₁ (proj₂ (execᴹ ex2))) ⟧ᵖ tt ≡ 2
  _ = refl

  _ : PSem.⟦ unparam (proj₁ (proj₂ (execᴹ ex3))) ⟧ᵖ tt ≡ 6
  _ = refl

  _ : PSem.⟦ unparam (proj₁ (proj₂ (execᴹ ex4))) ⟧ᵖ tt ≡ 3
  _ = refl

module Gexamples where

  open StarReasoning _→ᴳ_

  {- takes quite long to type check; TODO: find out why

  _ : execᴳ ex1 ≡ (_ , _ , (begin
                              ⟨ ⋄ ╎ push (push (app (lam (inc (rec (var 0) (param (# 1))) (return (param (# 2))))) (param (# 3))) (return (param (# 4)))) (return (param (# 5))) ╎ wkext-id ╎ GCM.◻ ⟩
                  ⟶⟨ push→ ⟩ ⟨ ⋄ ╎ push (app (lam (inc (rec (var 0) (param (# 1))) (return (param (# 2))))) (param (# 3))) (return (param (# 4))) ╎ WkExt.wkext-id ╎ < return (param (# 5)) ； wkext-id >∷ ◻ ⟩
                  ⟶⟨ push→ ⟩ ⟨ ⋄ ╎ app (lam (inc (rec (var 0) (param (# 1))) (return (param (# 2))))) (param (# 3)) ╎ WkExt.wkext-id ╎ < return (param (# 4)) ； WkExt.wkext-id >∷ (< return (param (# 5)) ； wkext-id >∷ ◻) ⟩
                  ⟶⟨ app→ ⟩  ⟨ ⋄ · param (# 3) ╎ inc (rec (var 0) (param (# 1))) (return (param (# 2))) ╎ WkExt.wkext-wk WkExt.wkext-id ╎ < return (param (# 4)) ； WkExt.wkext-id >∷ (< return (param (# 5)) ； WkExt.wkext-id >∷ ◻) ⟩
                  ⟶⟨ inc→ ⟩  ⟨ ⋄ · param (# 3) ·﹝ return (param (# 2)) ╎ WkExt.wkext-wk WkExt.wkext-id ╎ < return (param (# 4)) ； WkExt.wkext-id >∷ (< return (param (# 5)) ； WkExt.wkext-id >∷ ◻) ﹞ ╎ rec (var 0) (param (# 1)) ╎ wkext-wk (WkExt.wkext-wk WkExt.wkext-id) ╎ < return (param (# 4)) ； WkExt.wkext-id >∷ (< return (param (# 5)) ； WkExt.wkext-id >∷ ◻) ⟩
                  ⟶⟨ rec→ ⟩  ⟨ ⋄ · param (# 3) · param (# 1) ╎ return (param (# 2)) ╎ WkExt.wkext-wk (WkExt.wkext-wk WkExt.wkext-id) ╎ < return (param (# 4)) ； WkExt.wkext-id >∷ (< return (param (# 5)) ； WkExt.wkext-id >∷ ◻) ⟩
                  ⟶⟨ eval→ ⟩  ⟨_；_╎_╎_⟩ ⋄ (param (# 2)) WkExt.wkext-id (< return (param (# 4)) ； WkExt.wkext-id >∷ (< return (param (# 5)) ； WkExt.wkext-id >∷ ◻))
                  ⟶⟨ return→ ⟩ ⟨ ⋄ · param (# 2) ╎ return (param (# 4)) ╎ wkext-wk wkext-id ╎ < return (param (# 5)) ； WkExt.wkext-id >∷ ◻ ⟩
                  ⟶⟨ eval→ ⟩ ⟨_；_╎_╎_⟩ ⋄ (param (# 4)) WkExt.wkext-id (< return (param (# 5)) ； WkExt.wkext-id >∷ ◻)
                  ⟶⟨ return→ ⟩ ⟨ ⋄ · (param (# 4)) ╎  return (param (# 5)) ╎ wkext-wk wkext-id ╎ ◻ ⟩
                  ⟶⟨ eval→ ⟩ ⟨_；_╎_╎_⟩ ⋄ (param (# 5)) wkext-id ◻ ∎))
  _ = refl
  -}

  _ : execᴳ ex2 ≡ (_ , _ , (begin
                         ⟨ ⋄ ╎ inc (rec (var 0) (param (# 1))) (push (return (var 0)) (return (param (pvar 0 ⊕ pvar 0)))) ╎ wkext-id ╎ GCM.◻ ⟩ᶜ
                  ⟶⟨ inc→ ⟩ ⟨ ⋄ ·﹝ push (return (var 0)) (return (param (pvar 0 ⊕ pvar 0))) ╎ wkext-id ╎ ◻ ﹞ ╎ rec (var 0) (param (# 1)) ╎ wkext-wk wkext-id ╎ ◻ ⟩ᶜ
                  ⟶⟨ rec→ ⟩ ⟨ ⋄ · (param (# 1)) ╎ push (return (var 0)) (return (param (pvar 0 ⊕ pvar 0))) ╎ wkext-wk wkext-id ╎ ◻ ⟩ᶜ
                  ⟶⟨ push→ ⟩ ⟨ ⋄ · param (# 1) ╎ return (var 0) ╎ wkext-id ╎ < return (param (pvar 0 ⊕ pvar 0)) ； wkext-wk wkext-id >∷ ◻ ⟩ᶜ
                  ⟶⟨ eval→ ⟩ GCM.⟨ ⋄ · param (# 1) ╎ param (# 1) ╎ wkext-id ╎ < return (param (pvar 0 ⊕ pvar 0)) ； wkext-wk wkext-id >∷ ◻ ⟩ᵛ
                  ⟶⟨ return→ ⟩ ⟨ ⋄ · param (# 1) · param (# 1) ╎ return (param (pvar 0 ⊕ pvar 0)) ╎ wkext-wk (wkext-wk wkext-id) ╎ ◻ ⟩ᶜ
                  ⟶⟨ eval→ ⟩ GCM.⟨ ⋄ · param (# 1) · param (# 1) ╎ param (pvar 0 ⊕ pvar 0) ╎ wkext-wk (wkext-wk wkext-id) ╎ ◻ ⟩ᵛ ∎))
  _ = refl

module Commuted where

  _ : proj₁ (proj₂ (execᴹ ex5)) ≡ paramᵛ (# 2 ⊕ # 1)
  _ = refl

  _ : proj₁ (proj₂ (execᴹ ex6)) ≡ paramᵛ (# 1 ⊕ # 2)
  _ = refl

  _ : proj₁ (execᴳ ex5) ≡ GCM.⟨ GCM.⋄ · param (# 2) ╎ param ((pvar here) ⊕ # 1) ╎ wkext-wk wkext-id ╎ GCM.◻ ⟩ᵛ
  _ = refl

  ex5≈ex6 : ε ⊢ᶜ ex5 ≈ ex6 ∶ `𝓅
  ex5≈ex6 = inc-cong ≈-refl (return-cong (param-cong (⊕-comm _ _)))

  ex5-sem : (𝔐 : Model CMon) (R : Set) → Semantics.⟦_⟧ᶜ CMon 𝔐 R ex5 ≡ Semantics.⟦_⟧ᶜ CMon 𝔐 R ex6
  ex5-sem 𝔐 R = Semantics.eqComp CMon 𝔐 R ex5≈ex6

  _ : PSem.⟦ unparam (proj₁ (proj₂ (execᴹ ex5))) ⟧ᵖ tt ≡ PSem.⟦ unparam (proj₁ (proj₂ (execᴹ ex6))) ⟧ᵖ tt
  _ = refl
