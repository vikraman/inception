\begin{code}
module Inception.Param.Theory where

open import Data.Fin using (Fin)
open import Data.Nat using (ℕ)
open import Data.Vec using (Vec; []; _∷_)
open import Inception.Prelude

--------------------------------------------------------------------------
-- signatures

\end{code}
%<*Sig>
\begin{code}
record Sig : Set₁ where
  field
    Op : Set
    ar : Op → ℕ
\end{code}
%</Sig>
\begin{code}

--------------------------------------------------------------------------
-- terms

\end{code}
%<*Term>
\begin{code}
module _ (Σ : Sig) where

  open Sig Σ

  data Term (n : ℕ) : Set where
    var : Fin n → Term n
    pop : (o : Op) → Vec (Term n) (ar o) → Term n
\end{code}
%</Term>
\begin{code}

--------------------------------------------------------------------------
-- equational signatures

\end{code}
%<*EqSig>
\begin{code}
record EqSig : Set₁ where
  field
    Eq : Set
    fv : Eq → ℕ
\end{code}
%</EqSig>
\begin{code}

open EqSig

--------------------------------------------------------------------------
-- theories

\end{code}
%<*Theory>
\begin{code}
record Theory : Set₁ where
  field
    sig : Sig
    eqs : EqSig
    lhs : (e : eqs .Eq) → Term sig (eqs .fv e)
    rhs : (e : eqs .Eq) → Term sig (eqs .fv e)
\end{code}
%</Theory>
\begin{code}

  open Sig sig public
  open EqSig eqs public

--------------------------------------------------------------------------
-- models

record Interp (Σ : Sig) : Set₁ where
  open Sig Σ
  field
    𝒟    : Set
    ⟦_⟧ᵒ : (o : Op) → Vec 𝒟 (ar o) → 𝒟

module _ {Σ : Sig} (I : Interp Σ) where

  open Sig Σ
  open Interp I

  mutual
    ⟦_⟧ᵗ : {n : ℕ} → Term Σ n → (Fin n → 𝒟) → 𝒟
    ⟦ var k ⟧ᵗ ρ    = ρ k
    ⟦ pop o ts ⟧ᵗ ρ = ⟦ o ⟧ᵒ (⟦ ts ⟧ᵗˢ ρ)

    ⟦_⟧ᵗˢ : {n m : ℕ} → Vec (Term Σ n) m → (Fin n → 𝒟) → Vec 𝒟 m
    ⟦ [] ⟧ᵗˢ ρ     = []
    ⟦ t ∷ ts ⟧ᵗˢ ρ = ⟦ t ⟧ᵗ ρ ∷ ⟦ ts ⟧ᵗˢ ρ

record Model (𝕋 : Theory) : Set₁ where
  open Theory 𝕋 using (sig; eqs; lhs; rhs)
  field
    interp : Interp sig
    sat    : (e : eqs .Eq) (ρ : Fin (eqs .fv e) → Interp.𝒟 interp) → ⟦_⟧ᵗ interp (lhs e) ρ ≡ ⟦_⟧ᵗ interp (rhs e) ρ

  open Interp interp public
\end{code}
