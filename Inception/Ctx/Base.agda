module Inception.Ctx.Base (Ty : Set) where

open import Agda.Builtin.FromNat using (Number)
open import Data.Nat using (ℕ; zero; suc)
import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl)

infixl 15 _∙_
infix  10 _∋_

--------------------------------------------------------------------------
-- contexts

data Ctx : Set where
  ε   : Ctx
  _∙_ : Ctx → Ty → Ctx

variable
  X X₀ X₁ X₂ X₃ Y Y₀ Y₁ Y₂ Y₃ Z Z₀ Z₁ Z₂ Z₃ U U₀ U₁ U₂ U₃ S S₀ S₁ S₂ S₃ T T₀ T₁ T₂ T₃ : Ty
  Γ Δ Ψ Ξ Γ₁ Γ₂ Δ₁ Δ₂ Ψ₁ Ψ₂ : Ctx

data _∋_ : Ctx → Ty → Set where
  here  : Γ ∙ X ∋ X
  there : Γ ∋ X → Γ ∙ Y ∋ X

there-injective : {i j : Γ ∋ X} → there {Y = Y} i ≡ there j → i ≡ j
there-injective refl = refl

--------------------------------------------------------------------------
-- variables as numerals

data Fits : Ctx → Ty → ℕ → Set where
  fits-here  : Fits (Γ ∙ X) X zero
  fits-there : {n : ℕ} → Fits Γ X n → Fits (Γ ∙ Y) X (suc n)

fits-mem : {n : ℕ} → Fits Γ X n → Γ ∋ X
fits-mem fits-here      = here
fits-mem (fits-there p) = there (fits-mem p)

instance
  fits-here-inst : {Γ : Ctx} {X : Ty} → Fits (Γ ∙ X) X zero
  fits-here-inst = fits-here

  fits-there-inst : {Γ : Ctx} {X Y : Ty} {n : ℕ} → {{Fits Γ X n}} → Fits (Γ ∙ Y) X (suc n)
  fits-there-inst {{p}} = fits-there p

instance
  number-∋ : {Γ : Ctx} {X : Ty} → Number (Γ ∋ X)
  number-∋ {Γ} {X} .Number.Constraint n = Fits Γ X n
  number-∋ .Number.fromNat n {{p}}      = fits-mem p
