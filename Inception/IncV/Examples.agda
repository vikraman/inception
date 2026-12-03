{-# OPTIONS --no-postfix-projections #-}

open import Inception.IncV.Data
import Inception.IncV.Syntax as Syntax using (Ty)
module Inception.IncV.Examples (𝒜 : Alg) (ℛ : Syntax.Ty 𝒜) where

open import Data.Vec
open import Inception.Prelude

𝒩 : Alg
𝒩 = record { 𝒟 = ℕ ; 𝒪 = ℕ → ℕ → ℕ ; ∣_∣ = λ _+_ → 2 ; apply = (λ { _+_ (x ∷ y ∷ []) → x + y }) }

open import Inception.IncV.Syntax 𝒩

open import Inception.IncV.Machine 𝒩 Syntax.`𝓅 renaming (_→ᶜ_ to _→ᴹ_; exec to execᴹ ; eval to evalᴹ ; eval-jump to eval-jumpᴹ)

import Inception.IncV.GCMachine 𝒩 Syntax.`𝓅 as GCM
open GCM renaming (_→ᶜ_ to _→ᴳ_)

open import Inception.IncV.Simulation 𝒩 Syntax.`𝓅
open import Inception.Rewriting

open import Data.Product using (_,_)

open import Relation.Binary.PropositionalEquality using (_≡_; refl)

ex1 : ε ⊢ᶜ (`𝓅)
ex1 = push (push (app (lam {X = `𝓅} (inc (rec (var here) (dat 1)) (return (dat 2)))) (dat 3)) (return (dat 4))) (return (dat 5))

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


module Gexamples where

  open StarReasoning _→ᴳ_

  --_ : execᴳ ex1 ≡ (_ , _ , push→ ◅ push→ ◅ app→ ◅ inc→ ◅ rec→ ◅ eval→ ◅ return→ ◅ eval→ ◅ return→ ◅ eval→ ◅ ε)
  --_ = refl

  --_ : execᴳ-quick ex1 ≡ (_ , (push→ ◅ push→ ◅ app→ ◅ inc→ ◅ rec→ ◅ eval→ ◅ return→ ◅ eval→ ◅ return→ ◅ eval→ ◅ ε))
  --_ = refl



{-

module TMexamples where

  open StarReasoning _→ᵀᴹ_
  open Reduction _→ᵀᴹ_ renaming (_~>*_ to _→ᵀᴹ*_)

  _ : (execᵀᴹ ex15) ≡ (_ , _ , (push→ ◅ push→ ◅ app→ ◅ sub→ ◅ var→ ◅ eval→ ◅ return→ ◅ eval→ ◅ return→ ◅ eval→ ◅ ε))
  _ = refl

  _ : (execᵀᴹ ex15) ≡ (TM.⟨ unit ； ⋄ · unit · unit · unit ╎ wk-wk (wk-wk (wk-wk wk-ε)) ╎ ◻ ⟩ , _ , (begin
                 TM.⟨ ex15 ╎ ⋄ ╎ wk-ε ╎ TM.◻ ⟩
      ⟶⟨ push→ ⟩ TM.⟨ push (app (lam (sub (var (var here)) (return unit))) unit) (return unit) ╎ ⋄ ╎ wk-id ╎ TM.< return unit ； ⋄ ； wk-ε >∷ ◻ ⟩
      ⟶⟨ push→ ⟩ TM.⟨ app (lam (sub (var (var here)) (return unit))) unit ╎ ⋄ ╎ wk-id ╎ TM.< return unit ； ⋄ ； wk-id >∷ (TM.< return unit ； ⋄ ； wk-ε >∷ ◻) ⟩
      ⟶⟨ app→ ⟩ TM.⟨ sub (var (var here)) (return unit) ╎ ⋄ · TM.eval unit ⋄ ╎ wk-wk wk-id ╎ TM.< return unit ； ⋄ ； wk-id >∷ (TM.< return unit ； ⋄ ； wk-ε >∷ ◻) ⟩
      ⟶⟨ sub→ ⟩ TM.⟨ var (var here) ╎ ⋄ · TM.eval unit ⋄ ·﹝ return unit ╎ wk-wk wk-id ╎ TM.< return unit ； ⋄ ； wk-id >∷ (TM.< return unit ； ⋄ ； wk-ε >∷ ◻) ﹞ ╎ wk-wk (wk-wk wk-id) ╎ TM.< return unit ； ⋄ ； wk-id >∷ (TM.< return unit ； ⋄ ； wk-ε >∷ ◻) ⟩
      ⟶⟨ var→ ⟩ TM.⟨ return unit ╎ ⋄ · TM.eval unit ⋄ ╎ wk-wk wk-id ╎ TM.< return unit ； ⋄ ； wk-id >∷ (TM.< return unit ； ⋄ ； wk-ε >∷ ◻) ⟩
      ⟶⟨ eval→ ⟩ TM.⟨ TM.eval unit (⋄ · TM.eval unit ⋄) ； ⋄ · TM.eval unit ⋄ ╎ wk-wk wk-id ╎ TM.< return unit ； ⋄ ； wk-id >∷ (TM.< return unit ； ⋄ ； wk-ε >∷ ◻) ⟩
      ⟶⟨ return→ ⟩ TM.⟨ return (wk-val (wk-cong (wk-wk wk-id)) unit) ╎ ⋄ · TM.eval unit ⋄ · TM.eval unit (⋄ · TM.eval unit ⋄) ╎ wk-wk (wk-trans (wk-wk wk-id) wk-id) ╎ TM.< return unit ； ⋄ ； wk-ε >∷ ◻ ⟩
      ⟶⟨ eval→ ⟩ TM.⟨ TM.eval (wk-val (wk-cong (wk-wk wk-id)) unit) (⋄ · TM.eval unit ⋄ · TM.eval unit (⋄ · TM.eval unit ⋄)) ； ⋄ · TM.eval unit ⋄ · TM.eval unit (⋄ · TM.eval unit ⋄) ╎ wk-wk (wk-trans (wk-wk wk-id) wk-id) ╎ TM.< return unit ； ⋄ ； wk-ε >∷ ◻ ⟩
      ⟶⟨ return→ ⟩ ⟨ return (wk-val (wk-cong (wk-wk (wk-trans (wk-wk wk-id) wk-id))) unit) ╎ ⋄ · TM.eval unit ⋄ · TM.eval unit (⋄ · TM.eval unit ⋄) · TM.eval (wk-val (wk-cong (wk-wk wk-id)) unit) (⋄ · TM.eval unit ⋄ · TM.eval unit (⋄ · TM.eval unit ⋄)) ╎ wk-wk (wk-trans (wk-wk (wk-trans (wk-wk wk-id) wk-id)) wk-ε) ╎ ◻ ⟩
      ⟶⟨ eval→ ⟩ TM.⟨ TM.eval (wk-val (wk-cong (wk-wk (wk-trans (wk-wk wk-id) wk-id))) unit) (⋄ · TM.eval unit ⋄ · TM.eval unit (⋄ · TM.eval unit ⋄) · TM.eval (wk-val (wk-cong (wk-wk wk-id)) unit) (⋄ · TM.eval unit ⋄ · TM.eval unit (⋄ · TM.eval unit ⋄))) ； ⋄ · TM.eval unit ⋄ · TM.eval unit (⋄ · TM.eval unit ⋄) · TM.eval (wk-val (wk-cong (wk-wk wk-id)) unit) (⋄ · TM.eval unit ⋄ · TM.eval unit (⋄ · TM.eval unit ⋄)) ╎ wk-wk (wk-trans (wk-wk (wk-trans (wk-wk wk-id) wk-id)) wk-ε) ╎ ◻ ⟩ ∎ ))
  _ = refl

module GCMexamples where

  open StarReasoning _→ᴳ_
  open Reduction _→ᴳ_ renaming (_~>*_ to _→ᴳ*_)

  _ = begin             ⟨ ⋄ ╎ ex15 ╎ wkext-ε ╎ ◻ ⟩
      ⟶⟨ push→ ⟩        ⟨ ⋄ ╎ push (app (lam (sub (var (var here)) (return unit))) unit) (return unit) ╎ wkext-id-π ╎ < return unit ； wkext-ε >∷ ◻ ⟩
      ⟶⟨ push→ ⟩        ⟨ ⋄ ╎ app (lam (sub (var (var here)) (return unit))) unit ╎ wkext-id-π ╎ < return unit ； wkext-id-π >∷ (< return unit ； wkext-ε >∷ ◻) ⟩
      ⟶⟨ app→ ⟩         ⟨ ⋄ · unit ╎ sub (var (var here)) (return unit) ╎ wkext-wk wkext-id ╎ < return unit ； wkext-id-π >∷ (< return unit ； wkext-ε >∷ ◻) ⟩
      ⟶⟨ sub→ ⟩         ⟨ ⋄ · unit ·﹝ return unit ╎ wkext-wk wkext-id ╎ < return unit ； wkext-id-π >∷ (< return unit ； wkext-ε >∷ ◻) ﹞ ╎ var (var here) ╎ wkext-wk (wkext-wk wkext-id) ╎ < return unit ； wkext-id-π >∷ (< return unit ； wkext-ε >∷ ◻) ⟩
      ⟶⟨ var→ ⟩         ⟨ ⋄ · unit ╎ return unit ╎ wkext-wk wkext-id ╎ < return unit ； wkext-id-π >∷ (< return unit ； wkext-ε >∷ ◻) ⟩
      ⟶⟨ eval→ ⟩    GCM.⟨ ⋄ ； unit ╎ wkext-id ╎ < return unit ； wkext-id >∷ (< return unit ； wkext-id >∷ ◻) ⟩
      ⟶⟨ return→ ⟩      ⟨ ⋄ · unit ╎ return (wk-val (wk-cong wk-ε) unit) ╎ wkext-wk wkext-id ╎ < return unit ； wkext-id >∷ ◻ ⟩
      ⟶⟨ eval→ ⟩    GCM.⟨ ⋄ ； unit ╎ wkext-id ╎ < return unit ； wkext-id >∷ ◻ ⟩
      ⟶⟨ return→ ⟩      ⟨ ⋄ · unit ╎ return (wk-val (wk-cong wk-ε) unit) ╎ wkext-wk wkext-id ╎ ◻ ⟩
      ⟶⟨ eval→ ⟩    GCM.⟨ ⋄ ； unit ╎ wkext-id ╎ ◻ ⟩ ∎

  -- _ : (execᴳ-quick ex15) ≡ (GCM.⟨ ⋄ ； unit ╎ wkext-ε ╎ ◻ ⟩ , (push→ ◅ push→ ◅ app→ ◅ sub→ ◅ var→ ◅ eval→ ◅ return→ ◅ eval→ ◅ return→ ◅ eval→ ◅ ε))
  -- _ = refl

ZZZ -}
