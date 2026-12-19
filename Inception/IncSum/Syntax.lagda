\begin{code}

{-# OPTIONS --no-postfix-projections #-}

open import Inception.IncSum.Data

module Inception.IncSum.Syntax (𝒜 : Alg) where

open import Inception.Prelude

open import Data.Empty using (⊥)
open import Data.Product using (proj₁; proj₂; _,_; _×_; Σ-syntax)

open import Data.List
open import Data.Vec

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong; trans; cong₂)
open Eq.≡-Reasoning

𝒟 = Alg.𝒟 𝒜
𝒪 = Alg.𝒪 𝒜
∣_∣ = Alg.∣_∣ 𝒜
apply = Alg.apply 𝒜

--------------------------------------------------------------------------

infixr 40 _`×_
infixr 40 _`+_
infixr 25 _`⇒_

data Ty : Set where
  `𝟙 : Ty
  _`+_ _`×_ _`⇒_ : Ty → Ty → Ty
  `ℓ `𝓅 : Ty

open import Inception.Ctx Ty public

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


  dat :   (D : 𝒟)
          -----------
          → Γ ⊢ᵛ `𝓅

  op :    (o : 𝒪) → (args : Vec (Γ ⊢ᵛ `𝓅) ∣ o ∣)
          ------------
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
  wk-args : Γ ⊇ Δ → {n : ℕ} → (args : Vec (Δ ⊢ᵛ `𝓅) n) → Vec (Γ ⊢ᵛ `𝓅) n
  wk-args π {n = zero} [] = []
  wk-args π {n = suc n} (W ∷ args) = wk-val π W ∷ wk-args π args

  wk-val : Γ ⊇ Δ → Δ ⊢ᵛ X → Γ ⊢ᵛ X
  wk-val π (var i)    = var (wk-mem π i)
  wk-val π (lam M)    = lam (wk-comp (wk-cong π) M)
  wk-val π (pair V W) = pair (wk-val π V) (wk-val π W)
  wk-val π unit       = unit
  wk-val π (inl V)    = inl (wk-val π V)
  wk-val π (inr V)    = inr (wk-val π V)
  wk-val π (dat N)    = dat N
  wk-val π (op o a)   = op o (wk-args π a)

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
  wk-args-id-β : {n : ℕ} → (args : Vec (Δ ⊢ᵛ `𝓅) n) → wk-args wk-id args ≡ args
  wk-args-id-β [] = refl
  wk-args-id-β (W ∷ args) = cong₂ _∷_ (wk-val-id-β W) (wk-args-id-β args)

  wk-val-id-β : (V : Γ ⊢ᵛ X) → wk-val wk-id V ≡ V
  wk-val-id-β (var i)    = refl
  wk-val-id-β (lam M)    = cong lam (wk-comp-id-β M)
  wk-val-id-β (pair V W) = cong₂ pair (wk-val-id-β V) (wk-val-id-β W)
  wk-val-id-β (inl V)    = cong inl (wk-val-id-β V)
  wk-val-id-β (inr V)    = cong inr (wk-val-id-β V)
  wk-val-id-β unit       = refl
  wk-val-id-β (dat D)    = refl
  wk-val-id-β (op o a)   = cong (op o) (wk-args-id-β a)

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
  wk-args-wk-η : {n : ℕ} → (args : Vec (Γ ⊢ᵛ `𝓅) n) → (π : Ψ ⊇ Δ) → (ρ : Δ ⊇ Γ) → wk-args π (wk-args ρ args) ≡ wk-args (wk-trans π ρ) args
  wk-args-wk-η [] π ρ = refl
  wk-args-wk-η (W ∷ args) π ρ = cong₂ _∷_ (wk-val-wk-η W π ρ) (wk-args-wk-η args π ρ)

  wk-val-wk-η : (V : Γ ⊢ᵛ X) → (π : Ψ ⊇ Δ) → (δ : Δ ⊇ Γ) → wk-val π (wk-val δ V) ≡ wk-val (wk-trans π δ) V
  wk-val-wk-η (var i) π δ    = refl
  wk-val-wk-η (lam M) π δ    = cong lam (wk-comp-wk-η M (wk-cong π) (wk-cong δ))
  wk-val-wk-η (pair V W) π δ = cong₂ pair (wk-val-wk-η V π δ) (wk-val-wk-η W π δ)
  wk-val-wk-η (inl V) π δ    = cong inl (wk-val-wk-η V π δ)
  wk-val-wk-η (inr V) π δ    = cong inr (wk-val-wk-η V π δ)
  wk-val-wk-η unit π δ       = refl
  wk-val-wk-η (dat D) π δ    = refl
  wk-val-wk-η (op o a) π δ   = cong (op o) (wk-args-wk-η a π δ)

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

mutual
  sub-args : Γ ⊢ Δ → {n : ℕ} → Vec (Δ ⊢ᵛ `𝓅) n → Vec (Γ ⊢ᵛ `𝓅) n
  sub-args θ [] = []
  sub-args θ (V ∷ args) = sub-val θ V ∷ sub-args θ args

  sub-val : Γ ⊢ Δ → Δ ⊢ᵛ X → Γ ⊢ᵛ X
  sub-val θ (var i) = sub-mem θ i
  sub-val θ (lam M) = lam (sub-comp (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) M)
  sub-val θ (pair V W) = pair (sub-val θ V) (sub-val θ W)
  sub-val θ (inl V) = inl (sub-val θ V)
  sub-val θ (inr V) = inr (sub-val θ V)
  sub-val θ (dat D) = dat D
  sub-val θ (op o a) = op o (sub-args θ a)
  sub-val θ unit = unit

  sub-comp : Γ ⊢ Δ → Δ ⊢ᶜ X → Γ ⊢ᶜ X
  sub-comp θ (return V) = return (sub-val θ V)
  sub-comp θ (pm V M) = pm (sub-val θ V) (sub-comp (sub-ex (sub-ex (sub-wk (wk-wk (wk-wk wk-id)) θ) (var (there here))) (var here)) M)
  sub-comp θ (case V M N) = case (sub-val θ V) (sub-comp (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) M) (sub-comp (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) N)
  sub-comp θ (push M N) = push (sub-comp θ M) (sub-comp (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) N)
  sub-comp θ (app V W) = app (sub-val θ V) (sub-val θ W)
  sub-comp θ (rec V W) = rec (sub-val θ V) (sub-val θ W)
  sub-comp θ (inc M N) = inc (sub-comp (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) M) (sub-comp (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) N)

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

datvec : {n : ℕ} → Vec 𝒟 n → Vec (Γ ⊢ᵛ `𝓅) n
datvec [] = []
datvec (d ∷ as) = dat d ∷ datvec as

variable
  V V₁ V₂ V₃ W W₁ W₂ : Γ ⊢ᵛ X
  M M₁ M₂ M₃ N N₁ N₂ : Γ ⊢ᶜ X

syntax EqVal Γ X e₁ e₂ = Γ ⊢ᵛ e₁ ≈ e₂ ∶ X

syntax EqComp Γ X e₁ e₂ = Γ ⊢ᶜ e₁ ≈ e₂ ∶ X

syntax EqArgs Γ args₁ args₂ = Γ ⊢ᵃ args₁ ≈ args₂

data EqVal (Γ : Ctx) : (X : Ty) → Γ ⊢ᵛ X → Γ ⊢ᵛ X → Set

data EqComp (Γ : Ctx) : (X : Ty) → Γ ⊢ᶜ X → Γ ⊢ᶜ X → Set

data EqArgs (Γ : Ctx) : {n : ℕ} → (Vec (Γ ⊢ᵛ `𝓅) n) → (Vec (Γ ⊢ᵛ `𝓅) n) → Set

data EqArgs Γ where

  ≈-empty :
            ------------------
            Γ ⊢ᵃ [] ≈ []

  ≈-cons :  {n : ℕ} {args₁ : Vec (Γ ⊢ᵛ `𝓅) n} {args₂ : Vec (Γ ⊢ᵛ `𝓅) n}
            → Γ ⊢ᵃ args₁ ≈ args₂ → Γ ⊢ᵛ V₁ ≈ V₂ ∶ `𝓅
            ------------------
            → Γ ⊢ᵃ (V₁ ∷ args₁) ≈ (V₂ ∷ args₂)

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

  op-cong : (o : 𝒪) → {args₁ args₂ : Vec (Γ ⊢ᵛ `𝓅) ∣ o ∣} → Γ ⊢ᵃ args₁ ≈ args₂
            ----------------------------------------
            → Γ ⊢ᵛ op o args₁ ≈ op o args₂ ∶ `𝓅

  -- data rules

  op-apply : {o : 𝒪} {as : Vec 𝒟 ∣ o ∣} {D : 𝒟}
              → apply o as ≡ D
              ----------------------------------------
              → Γ ⊢ᵛ op o (datvec as) ≈ dat D ∶ `𝓅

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
          → Γ ⊢ᶜ pm (pair V₁ V₂) M ≈ sub-comp (sub-ex (sub-ex sub-id V₁) V₂) M ∶ Z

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
          → Γ ⊢ᶜ inc (sub-comp sub-id M) (rec (wk V) (var here)) ≈ sub-comp (sub-ex sub-id V) M ∶ X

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
