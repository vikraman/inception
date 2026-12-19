\begin{code}

{-# OPTIONS --no-postfix-projections #-}

open import Inception.Param.Theory using (Theory)

module Inception.IncSum.Syntax (𝕋 : Theory) where

open import Inception.Prelude

open import Data.Empty using (⊥)
open import Data.Product using (proj₁; proj₂; _,_; _×_; Σ-syntax)

open import Data.List
open import Data.Vec

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong; trans; cong₂)
open Eq.≡-Reasoning

--------------------------------------------------------------------------

infixr 40 _`×_
infixr 40 _`+_
infixr 25 _`⇒_

data Ty : Set where
  `𝟙 : Ty
  _`+_ _`×_ _`⇒_ : Ty → Ty → Ty
  `ℓ `𝓅 : Ty

open import Inception.Ctx Ty public
open import Inception.Param Ty `𝓅 𝕋 public

syntax Val Γ X = Γ ⊢ᵛ X

data Val : Ctx → Ty → Set

syntax Comp Γ X = Γ ⊢ᶜ X

data Comp : Ctx → Ty → Set

\end{code}
%<*Val>
\begin{code}

data Val where

  var :   (i : Γ ∋ X)
          ----------
          → Γ ⊢ᵛ X

  lam :   (Γ ∙ X) ⊢ᶜ Y
          --------------
          → Γ ⊢ᵛ X `⇒ Y

  pair :  Γ ⊢ᵛ X → Γ ⊢ᵛ Y
          -----------------
          → Γ ⊢ᵛ X `× Y

  inl :   Γ ⊢ᵛ X
          -----------------
          → Γ ⊢ᵛ X `+ Y

  inr :   Γ ⊢ᵛ Y
          -----------------
          → Γ ⊢ᵛ X `+ Y

  unit :
          -----------
          Γ ⊢ᵛ `𝟙


  param : (t : Γ ⊢ᵖ)
          -----------
          → Γ ⊢ᵛ `𝓅

\end{code}
%</Val>
\begin{code}

\end{code}
%<*Comp>
\begin{code}

data Comp where

  return :  Γ ⊢ᵛ X
            ---------
            → Γ ⊢ᶜ X

  pm :      Γ ⊢ᵛ X `× Z → (Γ ∙ X ∙ Z) ⊢ᶜ Y
            -------------------------------
            → Γ ⊢ᶜ Y

  case :    Γ ⊢ᵛ X `+ Y → (Γ ∙ X) ⊢ᶜ Z → (Γ ∙ Y) ⊢ᶜ Z
            ----------------------------------------
            → Γ ⊢ᶜ Z

  push :    Γ ⊢ᶜ X → (Γ ∙ X) ⊢ᶜ Y
            --------------------
            → Γ ⊢ᶜ Y

  app :     Γ ⊢ᵛ X `⇒ Y → Γ ⊢ᵛ X
            ---------------------
            → Γ ⊢ᶜ Y

  rec :     Γ ⊢ᵛ `ℓ → Γ ⊢ᵛ `𝓅
            ------------------
            → Γ ⊢ᶜ X

  inc :     (Γ ∙ `ℓ) ⊢ᶜ X → (Γ ∙ `𝓅) ⊢ᶜ X
            -------------------------------
            → Γ ⊢ᶜ X

\end{code}
%</Comp>
\begin{code}

mutual
  wk-val : Γ ⊇ Δ → Δ ⊢ᵛ X → Γ ⊢ᵛ X
  wk-val π (var i)    = var (wk-mem π i)
  wk-val π (lam M)    = lam (wk-comp (wk-cong π) M)
  wk-val π (pair V W) = pair (wk-val π V) (wk-val π W)
  wk-val π unit       = unit
  wk-val π (inl V)    = inl (wk-val π V)
  wk-val π (inr V)    = inr (wk-val π V)
  wk-val π (param t)  = param (wk-p π t)

  wk-comp : Γ ⊇ Δ → Δ ⊢ᶜ X → Γ ⊢ᶜ X
  wk-comp π (return W) = return (wk-val π W)
  wk-comp π (pm W M)   = pm (wk-val π W) (wk-comp (wk-cong (wk-cong π)) M)
  wk-comp π (case V M N) = case (wk-val π V) (wk-comp (wk-cong π) M) (wk-comp (wk-cong π) N)
  wk-comp π (push M N) = push (wk-comp π M) (wk-comp (wk-cong π) N)
  wk-comp π (app V W)  = app (wk-val π V) (wk-val π W)
  wk-comp π (rec V W)  = rec (wk-val π V) (wk-val π W)
  wk-comp π (inc M N)  = inc (wk-comp (wk-cong π) M) (wk-comp (wk-cong π) N)

wk : Γ ⊢ᵛ X → (Γ ∙ Y) ⊢ᵛ X
wk = wk-val (wk-wk wk-id)

mutual
  wk-val-id-β : (V : Γ ⊢ᵛ X) → wk-val wk-id V ≡ V
  wk-val-id-β (var i)    = refl
  wk-val-id-β (lam M)    = cong lam (wk-comp-id-β M)
  wk-val-id-β (pair V W) = cong₂ pair (wk-val-id-β V) (wk-val-id-β W)
  wk-val-id-β (inl V)    = cong inl (wk-val-id-β V)
  wk-val-id-β (inr V)    = cong inr (wk-val-id-β V)
  wk-val-id-β unit       = refl
  wk-val-id-β (param t)  = refl

  wk-comp-id-β : (M : Γ ⊢ᶜ X) → wk-comp wk-id M ≡ M
  wk-comp-id-β (return V) = cong return (wk-val-id-β V)
  wk-comp-id-β (pm V M)   = cong₂ pm (wk-val-id-β V) (wk-comp-id-β M)
  wk-comp-id-β (case V M N) = trans (cong₂ (case (wk-val wk-id V)) (wk-comp-id-β M) (wk-comp-id-β N)) (cong (λ x → case x M N) (wk-val-id-β V))
  wk-comp-id-β (push M N) = cong₂ push (wk-comp-id-β M) (wk-comp-id-β N)
  wk-comp-id-β (app V W)  = cong₂ app (wk-val-id-β V) (wk-val-id-β W)
  wk-comp-id-β (rec V W)  = cong₂ rec (wk-val-id-β V) (wk-val-id-β W)
  wk-comp-id-β (inc M N)  = cong₂ inc (wk-comp-id-β M) (wk-comp-id-β N)

{-# REWRITE wk-val-id-β wk-comp-id-β #-}

mutual
  wk-val-wk-η : (V : Γ ⊢ᵛ X) → (π : Ψ ⊇ Δ) → (δ : Δ ⊇ Γ) → wk-val π (wk-val δ V) ≡ wk-val (wk-trans π δ) V
  wk-val-wk-η (var i) π δ    = refl
  wk-val-wk-η (lam M) π δ    = cong lam (wk-comp-wk-η M (wk-cong π) (wk-cong δ))
  wk-val-wk-η (pair V W) π δ = cong₂ pair (wk-val-wk-η V π δ) (wk-val-wk-η W π δ)
  wk-val-wk-η (inl V) π δ    = cong inl (wk-val-wk-η V π δ)
  wk-val-wk-η (inr V) π δ    = cong inr (wk-val-wk-η V π δ)
  wk-val-wk-η unit π δ       = refl
  wk-val-wk-η (param t) π δ  = refl

  wk-comp-wk-η : (M : Γ ⊢ᶜ X) → (π : Ψ ⊇ Δ) → (δ : Δ ⊇ Γ) → wk-comp π (wk-comp δ M) ≡ wk-comp (wk-trans π δ) M
  wk-comp-wk-η (return V) π δ = cong return (wk-val-wk-η V π δ)
  wk-comp-wk-η (pm V M) π δ   = cong₂ pm (wk-val-wk-η V π δ) (wk-comp-wk-η M (wk-cong (wk-cong π)) (wk-cong (wk-cong δ)))
  wk-comp-wk-η (case V M N) π δ  = cong₃ case (wk-val-wk-η V π δ) (wk-comp-wk-η M (wk-cong π) (wk-cong δ)) (wk-comp-wk-η N (wk-cong π) (wk-cong δ))
  wk-comp-wk-η (push M N) π δ = cong₂ push (wk-comp-wk-η M π δ) (wk-comp-wk-η N (wk-cong π) (wk-cong δ))
  wk-comp-wk-η (app V W) π δ  = cong₂ app (wk-val-wk-η V π δ) (wk-val-wk-η W π δ)
  wk-comp-wk-η (rec V W) π δ  = cong₂ rec (wk-val-wk-η V π δ) (wk-val-wk-η W π δ)
  wk-comp-wk-η (inc M N) π δ  = cong₂ inc (wk-comp-wk-η M (wk-cong π) (wk-cong δ)) (wk-comp-wk-η N (Wk.wk-cong π) (wk-cong δ))

{-# REWRITE wk-val-wk-η wk-comp-wk-η #-}

mutual
  wk-val-ε-η : (V : ε ⊢ᵛ X) → wk-val wk-ε V ≡ V
  wk-val-ε-η V = wk-val-id-β V

  wk-comp-ε-η : (M : ε ⊢ᶜ X) → wk-comp wk-ε M ≡ M
  wk-comp-ε-η M = wk-comp-id-β M

{-# REWRITE wk-val-ε-η wk-comp-ε-η #-}

syntax Subᵛ Γ Δ = Γ ⊢ Δ

Subᵛ : Ctx → Ctx → Set
Subᵛ Γ = Sub (Val Γ)

sub-wk : Γ ⊇ Δ → Δ ⊢ Ψ → Γ ⊢ Ψ
sub-wk π = sub-map (wk-val π)

sub-id : Γ ⊢ Γ
sub-id {Γ = ε} = sub-ε
sub-id {Γ = Γ ∙ X} = sub-ex (sub-wk (wk-wk wk-id) sub-id) (var here)

toP : Γ ⊢ᵛ `𝓅 → Γ ⊢ᵖ
toP (var i)   = pvar i
toP (param t) = t

mutual
  sub-val : Γ ⊢ Δ → Δ ⊢ᵛ X → Γ ⊢ᵛ X
  sub-val θ (var i) = sub-mem θ i
  sub-val θ (lam M) = lam (sub-comp (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) M)
  sub-val θ (pair V W) = pair (sub-val θ V) (sub-val θ W)
  sub-val θ (inl V) = inl (sub-val θ V)
  sub-val θ (inr V) = inr (sub-val θ V)
  sub-val θ (param t) = param (sub-p toP θ t)
  sub-val θ unit = unit

  sub-comp : Γ ⊢ Δ → Δ ⊢ᶜ X → Γ ⊢ᶜ X
  sub-comp θ (return V) = return (sub-val θ V)
  sub-comp θ (pm V M) = pm (sub-val θ V) (sub-comp (sub-ex (sub-ex (sub-wk (wk-wk (wk-wk wk-id)) θ) (var (there here))) (var here)) M)
  sub-comp θ (case V M N) = case (sub-val θ V) (sub-comp (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) M) (sub-comp (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) N)
  sub-comp θ (push M N) = push (sub-comp θ M) (sub-comp (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) N)
  sub-comp θ (app V W) = app (sub-val θ V) (sub-val θ W)
  sub-comp θ (rec V W) = rec (sub-val θ V) (sub-val θ W)
  sub-comp θ (inc M N) = inc (sub-comp (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) M) (sub-comp (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) N)

--------------------------------------------------------------------------
-- substitution metatheory

sub-lift : Γ ⊢ Δ → (Γ ∙ X) ⊢ (Δ ∙ X)
sub-lift θ = sub-ex (sub-wk (wk-wk wk-id) θ) (var here)

sub-lift² : Γ ⊢ Δ → (Γ ∙ X ∙ Y) ⊢ (Δ ∙ X ∙ Y)
sub-lift² θ = sub-ex (sub-ex (sub-wk (wk-wk (wk-wk wk-id)) θ) (var (there here))) (var here)

toP-wk-η : (π : Γ ⊇ Δ) (V : Δ ⊢ᵛ `𝓅) → wk-p π (toP V) ≡ toP (wk-val π V)
toP-wk-η π (var i)   = refl
toP-wk-η π (param t) = refl

toP-sub-η : (θ : Γ ⊢ Δ) (V : Δ ⊢ᵛ `𝓅) → sub-p toP θ (toP V) ≡ toP (sub-val θ V)
toP-sub-η θ (var i)   = refl
toP-sub-η θ (param t) = refl

param-wk-sub-η : (π : Ψ ⊇ Γ) (θ : Γ ⊢ Δ) (t : Δ ⊢ᵖ) → wk-p π (sub-p toP θ t) ≡ sub-p toP (sub-wk π θ) t
param-wk-sub-η π θ t = trans (wk-p-sub-η π toP θ t) (trans (sub-p-ext (toP-wk-η π) θ t) (sym (sub-p-map-η toP (wk-val π) θ t)))
{-# REWRITE param-wk-sub-η #-}

mutual
  wk-val-sub-η : (π : Ψ ⊇ Γ) (θ : Γ ⊢ Δ) (V : Δ ⊢ᵛ X) → wk-val π (sub-val θ V) ≡ sub-val (sub-wk π θ) V
  wk-val-sub-η π θ (var i)    = refl
  wk-val-sub-η π θ (lam M)    = cong lam (wk-comp-sub-η (wk-cong π) (sub-lift θ) M)
  wk-val-sub-η π θ (pair V W) = cong₂ pair (wk-val-sub-η π θ V) (wk-val-sub-η π θ W)
  wk-val-sub-η π θ (inl V)    = cong inl (wk-val-sub-η π θ V)
  wk-val-sub-η π θ (inr V)    = cong inr (wk-val-sub-η π θ V)
  wk-val-sub-η π θ unit       = refl
  wk-val-sub-η π θ (param t)  = refl

  wk-comp-sub-η : (π : Ψ ⊇ Γ) (θ : Γ ⊢ Δ) (M : Δ ⊢ᶜ X) → wk-comp π (sub-comp θ M) ≡ sub-comp (sub-wk π θ) M
  wk-comp-sub-η π θ (return V)   = cong return (wk-val-sub-η π θ V)
  wk-comp-sub-η π θ (pm V M)     = cong₂ pm (wk-val-sub-η π θ V) (wk-comp-sub-η (wk-cong (wk-cong π)) (sub-lift² θ) M)
  wk-comp-sub-η π θ (case V M N) = cong₃ case (wk-val-sub-η π θ V) (wk-comp-sub-η (wk-cong π) (sub-lift θ) M) (wk-comp-sub-η (wk-cong π) (sub-lift θ) N)
  wk-comp-sub-η π θ (push M N)   = cong₂ push (wk-comp-sub-η π θ M) (wk-comp-sub-η (wk-cong π) (sub-lift θ) N)
  wk-comp-sub-η π θ (app V W)    = cong₂ app (wk-val-sub-η π θ V) (wk-val-sub-η π θ W)
  wk-comp-sub-η π θ (rec V W)    = cong₂ rec (wk-val-sub-η π θ V) (wk-val-sub-η π θ W)
  wk-comp-sub-η π θ (inc M N)    = cong₂ inc (wk-comp-sub-η (wk-cong π) (sub-lift θ) M) (wk-comp-sub-η (wk-cong π) (sub-lift θ) N)

{-# REWRITE wk-val-sub-η wk-comp-sub-η #-}

sub-pre-idl-β : (π : Γ ⊇ Ψ) → sub-pre (sub-id {Γ}) π ≡ sub-wk π (sub-id {Ψ})
sub-pre-idl-β wk-ε        = refl
sub-pre-idl-β (wk-cong π) = cong (λ θ → sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) (sub-pre-idl-β π)
sub-pre-idl-β (wk-wk π)   = cong (sub-wk (wk-wk wk-id)) (sub-pre-idl-β π)
{-# REWRITE sub-pre-idl-β #-}

param-sub-wk-η : (θ : Γ ⊢ Δ) (π : Δ ⊇ Ψ) (t : Ψ ⊢ᵖ) → sub-p toP θ (wk-p π t) ≡ sub-p toP (sub-pre θ π) t
param-sub-wk-η θ π t = sub-p-wk-η toP θ π t
{-# REWRITE param-sub-wk-η #-}

mutual
  sub-val-wk-η : (θ : Γ ⊢ Δ) (π : Δ ⊇ Ψ) (V : Ψ ⊢ᵛ X) → sub-val θ (wk-val π V) ≡ sub-val (sub-pre θ π) V
  sub-val-wk-η θ π (var i)    = refl
  sub-val-wk-η θ π (lam M)    = cong lam (sub-comp-wk-η (sub-lift θ) (wk-cong π) M)
  sub-val-wk-η θ π (pair V W) = cong₂ pair (sub-val-wk-η θ π V) (sub-val-wk-η θ π W)
  sub-val-wk-η θ π (inl V)    = cong inl (sub-val-wk-η θ π V)
  sub-val-wk-η θ π (inr V)    = cong inr (sub-val-wk-η θ π V)
  sub-val-wk-η θ π unit       = refl
  sub-val-wk-η θ π (param t)  = refl

  sub-comp-wk-η : (θ : Γ ⊢ Δ) (π : Δ ⊇ Ψ) (M : Ψ ⊢ᶜ X) → sub-comp θ (wk-comp π M) ≡ sub-comp (sub-pre θ π) M
  sub-comp-wk-η θ π (return V)   = cong return (sub-val-wk-η θ π V)
  sub-comp-wk-η θ π (pm V M)     = cong₂ pm (sub-val-wk-η θ π V) (sub-comp-wk-η (sub-lift² θ) (wk-cong (wk-cong π)) M)
  sub-comp-wk-η θ π (case V M N) = cong₃ case (sub-val-wk-η θ π V) (sub-comp-wk-η (sub-lift θ) (wk-cong π) M) (sub-comp-wk-η (sub-lift θ) (wk-cong π) N)
  sub-comp-wk-η θ π (push M N)   = cong₂ push (sub-comp-wk-η θ π M) (sub-comp-wk-η (sub-lift θ) (wk-cong π) N)
  sub-comp-wk-η θ π (app V W)    = cong₂ app (sub-val-wk-η θ π V) (sub-val-wk-η θ π W)
  sub-comp-wk-η θ π (rec V W)    = cong₂ rec (sub-val-wk-η θ π V) (sub-val-wk-η θ π W)
  sub-comp-wk-η θ π (inc M N)    = cong₂ inc (sub-comp-wk-η (sub-lift θ) (wk-cong π) M) (sub-comp-wk-η (sub-lift θ) (wk-cong π) N)

{-# REWRITE sub-val-wk-η sub-comp-wk-η #-}

param-sub-sub-η : (θ₁ : Γ ⊢ Δ) (θ₂ : Δ ⊢ Ψ) (t : Ψ ⊢ᵖ) → sub-p toP θ₁ (sub-p toP θ₂ t) ≡ sub-p toP (sub-map (sub-val θ₁) θ₂) t
param-sub-sub-η θ₁ θ₂ t = trans (sub-p-sub-η toP θ₁ toP θ₂ t) (trans (sub-p-ext (toP-sub-η θ₁) θ₂ t) (sym (sub-p-map-η toP (sub-val θ₁) θ₂ t)))
{-# REWRITE param-sub-sub-η #-}

mutual
  sub-val-sub-η : (θ₁ : Γ ⊢ Δ) (θ₂ : Δ ⊢ Ψ) (V : Ψ ⊢ᵛ X) → sub-val θ₁ (sub-val θ₂ V) ≡ sub-val (sub-map (sub-val θ₁) θ₂) V
  sub-val-sub-η θ₁ θ₂ (var i)    = refl
  sub-val-sub-η θ₁ θ₂ (lam M)    = cong lam (sub-comp-sub-η (sub-lift θ₁) (sub-lift θ₂) M)
  sub-val-sub-η θ₁ θ₂ (pair V W) = cong₂ pair (sub-val-sub-η θ₁ θ₂ V) (sub-val-sub-η θ₁ θ₂ W)
  sub-val-sub-η θ₁ θ₂ (inl V)    = cong inl (sub-val-sub-η θ₁ θ₂ V)
  sub-val-sub-η θ₁ θ₂ (inr V)    = cong inr (sub-val-sub-η θ₁ θ₂ V)
  sub-val-sub-η θ₁ θ₂ unit       = refl
  sub-val-sub-η θ₁ θ₂ (param t)  = refl

  sub-comp-sub-η : (θ₁ : Γ ⊢ Δ) (θ₂ : Δ ⊢ Ψ) (M : Ψ ⊢ᶜ X) → sub-comp θ₁ (sub-comp θ₂ M) ≡ sub-comp (sub-map (sub-val θ₁) θ₂) M
  sub-comp-sub-η θ₁ θ₂ (return V)   = cong return (sub-val-sub-η θ₁ θ₂ V)
  sub-comp-sub-η θ₁ θ₂ (pm V M)     = cong₂ pm (sub-val-sub-η θ₁ θ₂ V) (sub-comp-sub-η (sub-lift² θ₁) (sub-lift² θ₂) M)
  sub-comp-sub-η θ₁ θ₂ (case V M N) = cong₃ case (sub-val-sub-η θ₁ θ₂ V) (sub-comp-sub-η (sub-lift θ₁) (sub-lift θ₂) M) (sub-comp-sub-η (sub-lift θ₁) (sub-lift θ₂) N)
  sub-comp-sub-η θ₁ θ₂ (push M N)   = cong₂ push (sub-comp-sub-η θ₁ θ₂ M) (sub-comp-sub-η (sub-lift θ₁) (sub-lift θ₂) N)
  sub-comp-sub-η θ₁ θ₂ (app V W)    = cong₂ app (sub-val-sub-η θ₁ θ₂ V) (sub-val-sub-η θ₁ θ₂ W)
  sub-comp-sub-η θ₁ θ₂ (rec V W)    = cong₂ rec (sub-val-sub-η θ₁ θ₂ V) (sub-val-sub-η θ₁ θ₂ W)
  sub-comp-sub-η θ₁ θ₂ (inc M N)    = cong₂ inc (sub-comp-sub-η (sub-lift θ₁) (sub-lift θ₂) M) (sub-comp-sub-η (sub-lift θ₁) (sub-lift θ₂) N)

{-# REWRITE sub-val-sub-η sub-comp-sub-η #-}

sub-mem-id-β : (i : Γ ∋ X) → sub-mem (sub-id {Γ}) i ≡ var i
sub-mem-id-β here      = refl
sub-mem-id-β (there i) = cong (wk-val (wk-wk wk-id)) (sub-mem-id-β i)
{-# REWRITE sub-mem-id-β #-}

param-sub-ren-β : (π : Γ ⊇ Δ) (t : Δ ⊢ᵖ) → sub-p toP (sub-wk π sub-id) t ≡ wk-p π t
param-sub-ren-β π t = sub-p-ren-β π toP (sub-wk π sub-id) (λ i → refl) t
{-# REWRITE param-sub-ren-β #-}

mutual
  sub-val-ren-β : (π : Γ ⊇ Δ) (V : Δ ⊢ᵛ X) → sub-val (sub-wk π sub-id) V ≡ wk-val π V
  sub-val-ren-β π (var i)    = refl
  sub-val-ren-β π (lam M)    = cong lam (sub-comp-ren-β (wk-cong π) M)
  sub-val-ren-β π (pair V W) = cong₂ pair (sub-val-ren-β π V) (sub-val-ren-β π W)
  sub-val-ren-β π (inl V)    = cong inl (sub-val-ren-β π V)
  sub-val-ren-β π (inr V)    = cong inr (sub-val-ren-β π V)
  sub-val-ren-β π unit       = refl
  sub-val-ren-β π (param t)  = refl

  sub-comp-ren-β : (π : Γ ⊇ Δ) (M : Δ ⊢ᶜ X) → sub-comp (sub-wk π sub-id) M ≡ wk-comp π M
  sub-comp-ren-β π (return V)   = cong return (sub-val-ren-β π V)
  sub-comp-ren-β π (pm V M)     = cong₂ pm (sub-val-ren-β π V) (sub-comp-ren-β (wk-cong (wk-cong π)) M)
  sub-comp-ren-β π (case V M N) = cong₃ case (sub-val-ren-β π V) (sub-comp-ren-β (wk-cong π) M) (sub-comp-ren-β (wk-cong π) N)
  sub-comp-ren-β π (push M N)   = cong₂ push (sub-comp-ren-β π M) (sub-comp-ren-β (wk-cong π) N)
  sub-comp-ren-β π (app V W)    = cong₂ app (sub-val-ren-β π V) (sub-val-ren-β π W)
  sub-comp-ren-β π (rec V W)    = cong₂ rec (sub-val-ren-β π V) (sub-val-ren-β π W)
  sub-comp-ren-β π (inc M N)    = cong₂ inc (sub-comp-ren-β (wk-cong π) M) (sub-comp-ren-β (wk-cong π) N)

{-# REWRITE sub-val-ren-β sub-comp-ren-β #-}

sub-val-id-β : (V : Γ ⊢ᵛ X) → sub-val sub-id V ≡ V
sub-val-id-β = sub-val-ren-β wk-id

sub-comp-id-β : (M : Γ ⊢ᶜ X) → sub-comp sub-id M ≡ M
sub-comp-id-β = sub-comp-ren-β wk-id

{-# REWRITE sub-val-id-β sub-comp-id-β #-}

sub-∘-idr-β : (θ : Γ ⊢ Δ) → sub-map (sub-val θ) sub-id ≡ θ
sub-∘-idr-β sub-ε        = refl
sub-∘-idr-β (sub-ex θ V) = cong₂ sub-ex (sub-∘-idr-β θ) refl
{-# REWRITE sub-∘-idr-β #-}

-- syntactic sugar

letv : Γ ⊢ᵛ X → (Γ ∙ X) ⊢ᵛ Y
     ---------------------------
    → Γ ⊢ᵛ Y
letv V W = sub-val (sub-ex sub-id V) W

letc : Γ ⊢ᵛ X → (Γ ∙ X) ⊢ᶜ Y
     ---------------------------
     → Γ ⊢ᶜ Y
letc V M = sub-comp (sub-ex sub-id V) M

exchg : (Γ ∙ X ∙ Y) ⊢ (Γ ∙ Y ∙ X)
exchg = sub-ex (sub-ex (sub-wk (wk-wk (wk-wk wk-id)) sub-id) (var here)) (var (there here))

variable
  V V₁ V₂ V₃ W W₁ W₂ : Γ ⊢ᵛ X
  M M₁ M₂ M₃ N N₁ N₂ : Γ ⊢ᶜ X

syntax EqVal Γ X e₁ e₂ = Γ ⊢ᵛ e₁ ≈ e₂ ∶ X

syntax EqComp Γ X e₁ e₂ = Γ ⊢ᶜ e₁ ≈ e₂ ∶ X

data EqVal (Γ : Ctx) : (X : Ty) → Γ ⊢ᵛ X → Γ ⊢ᵛ X → Set

data EqComp (Γ : Ctx) : (X : Ty) → Γ ⊢ᶜ X → Γ ⊢ᶜ X → Set

data EqVal Γ where

  -- equivalence rules
  ≈-refl  :
          -------------
          Γ ⊢ᵛ V ≈ V ∶ X

  ≈-sym   : Γ ⊢ᵛ V₁ ≈ V₂ ∶ X
          ------------------
          → Γ ⊢ᵛ V₂ ≈ V₁ ∶ X

  ≈-trans : Γ ⊢ᵛ V₁ ≈ V₂ ∶ X → Γ ⊢ᵛ V₂ ≈ V₃ ∶ X
          -------------------------------------
          → Γ ⊢ᵛ V₁ ≈ V₃ ∶ X

  -- congruence rules
  lam-cong : (Γ ∙ X) ⊢ᶜ M₁ ≈ M₂ ∶ Y
           ---------------------------------
           → Γ ⊢ᵛ lam M₁ ≈ lam M₂ ∶ X `⇒ Y

  pair-cong : Γ ⊢ᵛ V₁ ≈ V₂ ∶ X → Γ ⊢ᵛ W₁ ≈ W₂ ∶ Y
            ----------------------------------------
            → Γ ⊢ᵛ pair V₁ W₁ ≈ pair V₂ W₂ ∶ X `× Y

  inl-cong : Γ ⊢ᵛ V₁ ≈ V₂ ∶ X
            ----------------------------------------
            → Γ ⊢ᵛ inl V₁ ≈ inl V₂ ∶ X `+ Y

  inr-cong : Γ ⊢ᵛ V₁ ≈ V₂ ∶ Y
            ----------------------------------------
            → Γ ⊢ᵛ inr V₁ ≈ inr V₂ ∶ X `+ Y

  -- parameter rules

  param-cong : {t u : Γ ⊢ᵖ} → Γ ⊢ᵖ t ≈ u
             ----------------------------------------
             → Γ ⊢ᵛ param t ≈ param u ∶ `𝓅

  param-var : (i : Γ ∋ `𝓅)
            ----------------------------------------
            → Γ ⊢ᵛ param (pvar i) ≈ var i ∶ `𝓅

  -- beta/eta rules

  unit-eta : (V : Γ ⊢ᵛ `𝟙)
           ------------------------
           → Γ ⊢ᵛ V ≈ unit ∶ `𝟙

  lam-eta : (V : Γ ⊢ᵛ X `⇒ Y)
          ---------------------------
          → Γ ⊢ᵛ V ≈ lam (app (wk V) (var here)) ∶ X `⇒ Y

data EqComp Γ where

  -- equivalence rules
  ≈-refl  :
          -------------
          Γ ⊢ᶜ M ≈ M ∶ X

  ≈-sym   : Γ ⊢ᶜ M₁ ≈ M₂ ∶ X
          -------------------
          → Γ ⊢ᶜ M₂ ≈ M₁ ∶ X

  ≈-trans : Γ ⊢ᶜ M₁ ≈ M₂ ∶ X → Γ ⊢ᶜ M₂ ≈ M₃ ∶ X
          -------------------------------------
          → Γ ⊢ᶜ M₁ ≈ M₃ ∶ X

  -- congruence rules
  return-cong : Γ ⊢ᵛ V₁ ≈ V₂ ∶ X
             -----------------------------
             → Γ ⊢ᶜ return V₁ ≈ return V₂ ∶ X

  pm-cong : Γ ⊢ᵛ V₁ ≈ V₂ ∶ X `× Y → (Γ ∙ X ∙ Y) ⊢ᶜ M₁ ≈ M₂ ∶ Z
            -------------------------------------------------------------------
            → Γ ⊢ᶜ pm V₁ M₁ ≈ pm V₂ M₂ ∶ Z

  case-cong : Γ ⊢ᵛ V₁ ≈ V₂ ∶ X `+ Y → (Γ ∙ X ) ⊢ᶜ M₁ ≈ M₂ ∶ Z → (Γ ∙ Y) ⊢ᶜ N₁ ≈ N₂ ∶ Z
            -------------------------------------------------------------------
            → Γ ⊢ᶜ case V₁ M₁ N₁ ≈ case V₂ M₂ N₂ ∶ Z

  push-cong : Γ ⊢ᶜ M₁ ≈ M₂ ∶ X → (Γ ∙ X) ⊢ᶜ N₁ ≈ N₂ ∶ Y
            ---------------------------------------------------
            → Γ ⊢ᶜ push M₁ N₁ ≈ push M₂ N₂ ∶ Y

  app-cong : Γ ⊢ᵛ V₁ ≈ V₂ ∶ X `⇒ Y → Γ ⊢ᵛ W₁ ≈ W₂ ∶ X
            ------------------------------------------------
            → Γ ⊢ᶜ app V₁ W₁ ≈ app V₂ W₂ ∶ Y

  rec-cong : Γ ⊢ᵛ V₁ ≈ V₂ ∶ `ℓ → Γ ⊢ᵛ W₁ ≈ W₂ ∶ `𝓅
            ----------------------------------------
            → Γ ⊢ᶜ rec V₁ W₁ ≈ rec V₂ W₂ ∶ X

  inc-cong : (Γ ∙ `ℓ) ⊢ᶜ M₁ ≈ M₂ ∶ X → (Γ ∙ `𝓅) ⊢ᶜ N₁ ≈ N₂ ∶ X
            ----------------------------------------------------
            → Γ ⊢ᶜ inc M₁ N₁ ≈ inc M₂ N₂ ∶ X

  -- beta/eta rules

  pm-beta : (V : Γ ⊢ᵛ X) → (W : Γ ⊢ᵛ Y) → (M : (Γ ∙ X ∙ Y) ⊢ᶜ Z)
          ------------------------------------------------------------------------
          → Γ ⊢ᶜ pm (pair V W) M ≈ sub-comp (sub-ex (sub-ex sub-id V) W) M ∶ Z

  pm-eta : (V : Γ ⊢ᵛ X `× Y) → (M : (Γ ∙ (X `× Y)) ⊢ᶜ Z)
         -------------------------------------------------------------------------------------------
         → Γ ⊢ᶜ sub-comp (sub-ex sub-id V) M ≈ pm V (sub-comp (sub-ex (sub-wk (wk-wk (wk-wk wk-id)) sub-id) (pair (var (there here)) (var here))) M) ∶ Z

  return-beta : (V : Γ ⊢ᵛ X) → (M : (Γ ∙ X) ⊢ᶜ Y)
               ---------------------------------------------------------------
               → Γ ⊢ᶜ push (return V) M ≈ sub-comp (sub-ex sub-id V) M ∶ Y

  return-eta : (M : Γ ⊢ᶜ X)
              -----------------------
              → Γ ⊢ᶜ M ≈ push M (return (var here)) ∶ X

  push-eta : (M : Γ ⊢ᶜ X) → (N : (Γ ∙ X) ⊢ᶜ Y) → (P : (Γ ∙ Y) ⊢ᶜ Z)
           ----------------------------------------------------------------
           → Γ ⊢ᶜ push (push M N) P ≈ push M (push N (wk-comp (wk-cong (wk-wk wk-id)) P)) ∶ Z

  lam-beta : (M : (Γ ∙ X) ⊢ᶜ Y) → (V : Γ ⊢ᵛ X)
           ------------------------------------------------
           → Γ ⊢ᶜ app (lam M) V ≈ sub-comp (sub-ex sub-id V) M ∶ Y

  case-inl-beta : (V : Γ ⊢ᵛ X) → (M : (Γ ∙ X) ⊢ᶜ Z) (N : (Γ ∙ Y) ⊢ᶜ Z)
                ------------------------------------------------------------
                → Γ ⊢ᶜ case (inl V) M N ≈ sub-comp (sub-ex sub-id V) M ∶ Z

  case-inr-beta : (V : Γ ⊢ᵛ Y) → (M : (Γ ∙ X) ⊢ᶜ Z) (N : (Γ ∙ Y) ⊢ᶜ Z)
                ------------------------------------------------------------
                → Γ ⊢ᶜ case (inr V) M N ≈ sub-comp (sub-ex sub-id V) N ∶ Z

  case-eta : (V : Γ ⊢ᵛ X `+ Y) → (M : (Γ ∙ X `+ Y) ⊢ᶜ Z)
           ------------------------------------------------
           → Γ ⊢ᶜ sub-comp (sub-ex sub-id V) M ≈ case V (sub-comp (sub-ex (sub-wk (wk-wk wk-id) sub-id) (inl (var here))) M) (sub-comp (sub-ex (sub-wk (wk-wk wk-id) sub-id) (inr (var here))) M) ∶ Z

  -- rec/inc rules

  inc-weak : (M : Γ ⊢ᶜ X) → (N : (Γ ∙ `𝓅) ⊢ᶜ X)
           ------------------------------------------------
           → Γ ⊢ᶜ inc (wk-comp (wk-wk wk-id) M) N ≈ M ∶ X

  inc-subst : (M : (Γ ∙ `𝓅) ⊢ᶜ X) → (V : Γ ⊢ᵛ `𝓅)
            -----------------------------------------------------------------------
            → Γ ⊢ᶜ inc (rec (var here) (wk V)) M ≈ sub-comp (sub-ex sub-id V) M ∶ X

  inc-ext : (M : (Γ ∙ `ℓ) ⊢ᶜ X) → (V : Γ ⊢ᵛ `ℓ)
          ----------------------------------------------------------------------------------------
          → Γ ⊢ᶜ inc M (rec (wk V) (var here)) ≈ sub-comp (sub-ex sub-id V) M ∶ X

  inc-assoc : (M : (Γ ∙ `ℓ ∙ `ℓ) ⊢ᶜ X) → (N : (Γ ∙ `ℓ ∙ `𝓅) ⊢ᶜ X) → (P : (Γ ∙ `𝓅) ⊢ᶜ X)
            ------------------------------------------------------------------------------------------------------------------------------------------------------------
            → Γ ⊢ᶜ inc (inc M N) P ≈ inc (inc (sub-comp exchg M) (wk-comp (wk-cong (wk-wk wk-id)) P)) (inc (sub-comp exchg N) (wk-comp (wk-cong (wk-wk wk-id)) P)) ∶ X

  -- algebraicity rules

  rec-push : (V : Γ ⊢ᵛ `ℓ) → (W : Γ ⊢ᵛ `𝓅) → (M : (Γ ∙ `ℓ) ⊢ᶜ X)
           --------------------------------------------------------
           → Γ ⊢ᶜ push (rec V W) M ≈ rec V W ∶ X

  inc-push : (M : (Γ ∙ `ℓ) ⊢ᶜ X) → (N : (Γ ∙ `𝓅) ⊢ᶜ X) → (P : (Γ ∙ X) ⊢ᶜ Y)
           -------------------------------------------------------------------------------------------------------------------------------
           → Γ ⊢ᶜ push (inc M N) P ≈ inc (push M (wk-comp (wk-cong (wk-wk wk-id)) P)) (push N (wk-comp (wk-cong (wk-wk wk-id)) P)) ∶ Y

--------------------------------------------------------------------------
-- equational reasoning

open import Inception.Reasoning using (module Equational)

module ≈ᵛ-Reasoning {Γ X} = Equational (EqVal Γ X) ≈-refl ≈-sym ≈-trans
module ≈ᶜ-Reasoning {Γ X} = Equational (EqComp Γ X) ≈-refl ≈-sym ≈-trans

\end{code}
