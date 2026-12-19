module Inception.Param.Examples where

open import Data.Bool using (Bool; false; true; _∨_)
open import Data.Bool.Properties using (∨-assoc; ∨-comm; ∨-idem)
open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-assoc; +-comm)
open import Data.Vec using (Vec; []; _∷_)
import Inception.Param
open import Inception.Param.Theory
open import Inception.Prelude

private
  variable
    n : ℕ

open Interp using (𝒟; ⟦_⟧ᵒ)
open EqSig using (Eq; fv)
open Model using (interp; sat)
open Sig using (Op; ar)
open Theory using (sig; eqs; lhs; rhs)

private
  x₀ : {Σ : Sig} → Term Σ (suc n)
  x₀ = var zero

  x₁ : {Σ : Sig} → Term Σ (suc (suc n))
  x₁ = var (suc zero)

  x₂ : {Σ : Sig} → Term Σ (suc (suc (suc n)))
  x₂ = var (suc (suc zero))

--------------------------------------------------------------------------
-- commutative monoids with numerals

data CMonOp : Set where
  num  : ℕ → CMonOp
  plus : CMonOp

data CMonEq : Set where
  assoc comm unitl : CMonEq

CMonSig : Sig
CMonSig .Op           = CMonOp
CMonSig .ar (num _)   = 0
CMonSig .ar plus      = 2

private
  _⊕ᵗ_ : Term CMonSig n → Term CMonSig n → Term CMonSig n
  s ⊕ᵗ t = pop plus (s ∷ t ∷ [])


CMonEqSig : EqSig
CMonEqSig .Eq        = CMonEq
CMonEqSig .fv assoc  = 3
CMonEqSig .fv comm   = 2
CMonEqSig .fv unitl  = 1

CMon : Theory
CMon .sig            = CMonSig
CMon .eqs            = CMonEqSig
CMon .lhs assoc      = (x₀ ⊕ᵗ x₁) ⊕ᵗ x₂
CMon .lhs comm       = x₀ ⊕ᵗ x₁
CMon .lhs unitl      = pop (num 0) [] ⊕ᵗ x₀
CMon .rhs assoc      = x₀ ⊕ᵗ (x₁ ⊕ᵗ x₂)
CMon .rhs comm       = x₁ ⊕ᵗ x₀
CMon .rhs unitl      = x₀

ℕ-model : Model CMon
ℕ-model .interp .𝒟                             = ℕ
ℕ-model .interp .⟦_⟧ᵒ (num k) []               = k
ℕ-model .interp .⟦_⟧ᵒ plus (x ∷ y ∷ [])        = x + y
ℕ-model .sat assoc ρ = +-assoc (ρ zero) (ρ (suc zero)) (ρ (suc (suc zero)))
ℕ-model .sat comm  ρ = +-comm (ρ zero) (ρ (suc zero))
ℕ-model .sat unitl ρ = refl

--------------------------------------------------------------------------
-- join-semilattices with a bottom

data JSLOp : Set where
  bot join : JSLOp

data JSLEq : Set where
  assoc comm idem unitl : JSLEq

JSLSig : Sig
JSLSig .Op       = JSLOp
JSLSig .ar bot   = 0
JSLSig .ar join  = 2

private
  _⊔ᵗ_ : Term JSLSig n → Term JSLSig n → Term JSLSig n
  s ⊔ᵗ t = pop join (s ∷ t ∷ [])

JSLEqSig : EqSig
JSLEqSig .Eq        = JSLEq
JSLEqSig .fv assoc  = 3
JSLEqSig .fv comm   = 2
JSLEqSig .fv idem   = 1
JSLEqSig .fv unitl  = 1

JSL : Theory
JSL .sig            = JSLSig
JSL .eqs            = JSLEqSig
JSL .lhs assoc      = (x₀ ⊔ᵗ x₁) ⊔ᵗ x₂
JSL .lhs comm       = x₀ ⊔ᵗ x₁
JSL .lhs idem       = x₀ ⊔ᵗ x₀
JSL .lhs unitl      = pop bot [] ⊔ᵗ x₀
JSL .rhs assoc      = x₀ ⊔ᵗ (x₁ ⊔ᵗ x₂)
JSL .rhs comm       = x₁ ⊔ᵗ x₀
JSL .rhs idem       = x₀
JSL .rhs unitl      = x₀

Bool-model : Model JSL
Bool-model .interp .𝒟                        = Bool
Bool-model .interp .⟦_⟧ᵒ bot []              = false
Bool-model .interp .⟦_⟧ᵒ join (x ∷ y ∷ [])   = x ∨ y
Bool-model .sat assoc ρ = ∨-assoc (ρ zero) (ρ (suc zero)) (ρ (suc (suc zero)))
Bool-model .sat comm  ρ = ∨-comm (ρ zero) (ρ (suc zero))
Bool-model .sat idem  ρ = ∨-idem (ρ zero)
Bool-model .sat unitl ρ = refl

module CMonLaws (Ty : Set) (𝓅 : Ty) where

  open import Inception.Ctx Ty
  open Inception.Param Ty 𝓅 CMon

  infixl 30 _⊕_
  infix 40 #_

  #_ : ℕ → Γ ⊢ᵖ
  # k = pop (num k) []

  _⊕_ : Γ ⊢ᵖ → Γ ⊢ᵖ → Γ ⊢ᵖ
  s ⊕ t = pop plus (s ∷ t ∷ [])

  ⊕-assoc : (s t u : Γ ⊢ᵖ) → Γ ⊢ᵖ (s ⊕ t) ⊕ u ≈ s ⊕ (t ⊕ u)
  ⊕-assoc s t u = ax assoc (sub-ex (sub-ex (sub-ex sub-ε u) t) s)

  ⊕-comm : (s t : Γ ⊢ᵖ) → Γ ⊢ᵖ s ⊕ t ≈ t ⊕ s
  ⊕-comm s t = ax comm (sub-ex (sub-ex sub-ε t) s)

  ⊕-unitl : (t : Γ ⊢ᵖ) → Γ ⊢ᵖ # 0 ⊕ t ≈ t
  ⊕-unitl t = ax unitl (sub-ex sub-ε t)

  ⊕-unitr : (t : Γ ⊢ᵖ) → Γ ⊢ᵖ t ⊕ # 0 ≈ t
  ⊕-unitr t = ≈ᵖ-trans (⊕-comm t (# 0)) (⊕-unitl t)

module JSLLaws (Ty : Set) (𝓅 : Ty) where

  open import Inception.Ctx Ty
  open Inception.Param Ty 𝓅 JSL

  infixl 30 _⋎_

  ⊥ᵖ : Γ ⊢ᵖ
  ⊥ᵖ = pop bot []

  _⋎_ : Γ ⊢ᵖ → Γ ⊢ᵖ → Γ ⊢ᵖ
  s ⋎ t = pop join (s ∷ t ∷ [])

  ⋎-assoc : (s t u : Γ ⊢ᵖ) → Γ ⊢ᵖ (s ⋎ t) ⋎ u ≈ s ⋎ (t ⋎ u)
  ⋎-assoc s t u = ax assoc (sub-ex (sub-ex (sub-ex sub-ε u) t) s)

  ⋎-comm : (s t : Γ ⊢ᵖ) → Γ ⊢ᵖ s ⋎ t ≈ t ⋎ s
  ⋎-comm s t = ax comm (sub-ex (sub-ex sub-ε t) s)

  ⋎-idem : (t : Γ ⊢ᵖ) → Γ ⊢ᵖ t ⋎ t ≈ t
  ⋎-idem t = ax idem (sub-ex sub-ε t)

  ⋎-unitl : (t : Γ ⊢ᵖ) → Γ ⊢ᵖ ⊥ᵖ ⋎ t ≈ t
  ⋎-unitl t = ax unitl (sub-ex sub-ε t)
