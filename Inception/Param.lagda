\begin{code}
open import Inception.Param.Theory using (Theory)

module Inception.Param (Ty : Set) (𝓅 : Ty) (𝕋 : Theory) where

open import Data.Fin using (Fin; zero; suc)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Vec using (Vec; []; _∷_)
open import Inception.Ctx Ty
import Inception.Param.Theory as Th
open import Inception.Prelude
open import Relation.Binary.PropositionalEquality using (subst₂)

open Theory 𝕋

--------------------------------------------------------------------------
-- parameter terms

\end{code}
%<*Param>
\begin{code}
syntax Param Γ = Γ ⊢ᵖ

data Param (Γ : Ctx) : Set where
  pvar : (i : Γ ∋ 𝓅) → Γ ⊢ᵖ
  pop  : (o : Op) → Vec (Γ ⊢ᵖ) (ar o) → Γ ⊢ᵖ
\end{code}
%</Param>
\begin{code}

private
  variable
    n : ℕ
    t u v : Γ ⊢ᵖ
    ts us : Vec (Γ ⊢ᵖ) n

--------------------------------------------------------------------------
-- weakening

mutual
  wk-p : Γ ⊇ Δ → Δ ⊢ᵖ → Γ ⊢ᵖ
  wk-p π (pvar i)   = pvar (wk-mem π i)
  wk-p π (pop o ts) = pop o (wk-ps π ts)

  wk-ps : Γ ⊇ Δ → Vec (Δ ⊢ᵖ) n → Vec (Γ ⊢ᵖ) n
  wk-ps π []       = []
  wk-ps π (t ∷ ts) = wk-p π t ∷ wk-ps π ts

mutual
  wk-p-id-β : (t : Γ ⊢ᵖ) → wk-p wk-id t ≡ t
  wk-p-id-β (pvar i)   = refl
  wk-p-id-β (pop o ts) = cong (pop o) (wk-ps-id-β ts)

  wk-ps-id-β : (ts : Vec (Γ ⊢ᵖ) n) → wk-ps wk-id ts ≡ ts
  wk-ps-id-β []       = refl
  wk-ps-id-β (t ∷ ts) = cong₂ _∷_ (wk-p-id-β t) (wk-ps-id-β ts)

{-# REWRITE wk-p-id-β wk-ps-id-β #-}

wk-p-id-η : (π : Γ ⊇ Γ) (t : Γ ⊢ᵖ) → wk-p π t ≡ t
wk-p-id-η π t = cong (λ δ → wk-p δ t) (wk-id-η π)

wk-ps-id-η : (π : Γ ⊇ Γ) (ts : Vec (Γ ⊢ᵖ) n) → wk-ps π ts ≡ ts
wk-ps-id-η π ts = cong (λ δ → wk-ps δ ts) (wk-id-η π)

{-# REWRITE wk-p-id-η wk-ps-id-η #-}

mutual
  wk-p-wk-η : (t : Γ ⊢ᵖ) (π : Ψ ⊇ Δ) (δ : Δ ⊇ Γ) → wk-p π (wk-p δ t) ≡ wk-p (wk-trans π δ) t
  wk-p-wk-η (pvar i) π δ   = refl
  wk-p-wk-η (pop o ts) π δ = cong (pop o) (wk-ps-wk-η ts π δ)

  wk-ps-wk-η : (ts : Vec (Γ ⊢ᵖ) n) (π : Ψ ⊇ Δ) (δ : Δ ⊇ Γ) → wk-ps π (wk-ps δ ts) ≡ wk-ps (wk-trans π δ) ts
  wk-ps-wk-η [] π δ       = refl
  wk-ps-wk-η (t ∷ ts) π δ = cong₂ _∷_ (wk-p-wk-η t π δ) (wk-ps-wk-η ts π δ)

{-# REWRITE wk-p-wk-η wk-ps-wk-η #-}

--------------------------------------------------------------------------
-- substitution

module _ {P : Ty → Set} where

  mutual
    sub-p : (P 𝓅 → Γ ⊢ᵖ) → Sub P Δ → Δ ⊢ᵖ → Γ ⊢ᵖ
    sub-p f θ (pvar i)   = f (sub-mem θ i)
    sub-p f θ (pop o ts) = pop o (sub-ps f θ ts)

    sub-ps : (P 𝓅 → Γ ⊢ᵖ) → Sub P Δ → Vec (Δ ⊢ᵖ) n → Vec (Γ ⊢ᵖ) n
    sub-ps f θ []       = []
    sub-ps f θ (t ∷ ts) = sub-p f θ t ∷ sub-ps f θ ts

  mutual
    sub-p-ext : {f g : P 𝓅 → Γ ⊢ᵖ} → (∀ v → f v ≡ g v) → (θ : Sub P Δ) (t : Δ ⊢ᵖ) → sub-p f θ t ≡ sub-p g θ t
    sub-p-ext h θ (pvar i)   = h (sub-mem θ i)
    sub-p-ext h θ (pop o ts) = cong (pop o) (sub-ps-ext h θ ts)

    sub-ps-ext : {f g : P 𝓅 → Γ ⊢ᵖ} → (∀ v → f v ≡ g v) → (θ : Sub P Δ) (ts : Vec (Δ ⊢ᵖ) n) → sub-ps f θ ts ≡ sub-ps g θ ts
    sub-ps-ext h θ []       = refl
    sub-ps-ext h θ (t ∷ ts) = cong₂ _∷_ (sub-p-ext h θ t) (sub-ps-ext h θ ts)

  mutual
    sub-p-wk-η : (f : P 𝓅 → Γ ⊢ᵖ) (θ : Sub P Δ) (π : Δ ⊇ Ψ) (t : Ψ ⊢ᵖ) → sub-p f θ (wk-p π t) ≡ sub-p f (sub-pre θ π) t
    sub-p-wk-η f θ π (pvar i)   = refl
    sub-p-wk-η f θ π (pop o ts) = cong (pop o) (sub-ps-wk-η f θ π ts)

    sub-ps-wk-η : (f : P 𝓅 → Γ ⊢ᵖ) (θ : Sub P Δ) (π : Δ ⊇ Ψ) (ts : Vec (Ψ ⊢ᵖ) n) → sub-ps f θ (wk-ps π ts) ≡ sub-ps f (sub-pre θ π) ts
    sub-ps-wk-η f θ π []       = refl
    sub-ps-wk-η f θ π (t ∷ ts) = cong₂ _∷_ (sub-p-wk-η f θ π t) (sub-ps-wk-η f θ π ts)

  mutual
    wk-p-sub-η : (π : Ψ ⊇ Γ) (f : P 𝓅 → Γ ⊢ᵖ) (θ : Sub P Δ) (t : Δ ⊢ᵖ) → wk-p π (sub-p f θ t) ≡ sub-p (λ w → wk-p π (f w)) θ t
    wk-p-sub-η π f θ (pvar i)   = refl
    wk-p-sub-η π f θ (pop o ts) = cong (pop o) (wk-ps-sub-η π f θ ts)

    wk-ps-sub-η : (π : Ψ ⊇ Γ) (f : P 𝓅 → Γ ⊢ᵖ) (θ : Sub P Δ) (ts : Vec (Δ ⊢ᵖ) n) → wk-ps π (sub-ps f θ ts) ≡ sub-ps (λ w → wk-p π (f w)) θ ts
    wk-ps-sub-η π f θ []       = refl
    wk-ps-sub-η π f θ (t ∷ ts) = cong₂ _∷_ (wk-p-sub-η π f θ t) (wk-ps-sub-η π f θ ts)

  mutual
    sub-p-ren-β : (π : Γ ⊇ Δ) (f : P 𝓅 → Γ ⊢ᵖ) (θ : Sub P Δ) → (∀ i → f (sub-mem θ i) ≡ pvar (wk-mem π i))
                → (t : Δ ⊢ᵖ) → sub-p f θ t ≡ wk-p π t
    sub-p-ren-β π f θ h (pvar i)   = h i
    sub-p-ren-β π f θ h (pop o ts) = cong (pop o) (sub-ps-ren-β π f θ h ts)

    sub-ps-ren-β : (π : Γ ⊇ Δ) (f : P 𝓅 → Γ ⊢ᵖ) (θ : Sub P Δ) → (∀ i → f (sub-mem θ i) ≡ pvar (wk-mem π i))
                 → (ts : Vec (Δ ⊢ᵖ) n) → sub-ps f θ ts ≡ wk-ps π ts
    sub-ps-ren-β π f θ h []       = refl
    sub-ps-ren-β π f θ h (t ∷ ts) = cong₂ _∷_ (sub-p-ren-β π f θ h t) (sub-ps-ren-β π f θ h ts)

module _ {P Q : Ty → Set} where

  mutual
    sub-p-map-η : (f : Q 𝓅 → Γ ⊢ᵖ) (g : ∀ {X} → P X → Q X) (θ : Sub P Δ) (t : Δ ⊢ᵖ)
                → sub-p f (sub-map g θ) t ≡ sub-p (λ w → f (g w)) θ t
    sub-p-map-η f g θ (pvar i)   = refl
    sub-p-map-η f g θ (pop o ts) = cong (pop o) (sub-ps-map-η f g θ ts)

    sub-ps-map-η : (f : Q 𝓅 → Γ ⊢ᵖ) (g : ∀ {X} → P X → Q X) (θ : Sub P Δ) (ts : Vec (Δ ⊢ᵖ) n)
                 → sub-ps f (sub-map g θ) ts ≡ sub-ps (λ w → f (g w)) θ ts
    sub-ps-map-η f g θ []       = refl
    sub-ps-map-η f g θ (t ∷ ts) = cong₂ _∷_ (sub-p-map-η f g θ t) (sub-ps-map-η f g θ ts)

  mutual
    sub-p-sub-η : (f : P 𝓅 → Γ ⊢ᵖ) (θ : Sub P Δ) (g : Q 𝓅 → Δ ⊢ᵖ) (φ : Sub Q Ψ) (t : Ψ ⊢ᵖ)
                → sub-p f θ (sub-p g φ t) ≡ sub-p (λ w → sub-p f θ (g w)) φ t
    sub-p-sub-η f θ g φ (pvar i)   = refl
    sub-p-sub-η f θ g φ (pop o ts) = cong (pop o) (sub-ps-sub-η f θ g φ ts)

    sub-ps-sub-η : (f : P 𝓅 → Γ ⊢ᵖ) (θ : Sub P Δ) (g : Q 𝓅 → Δ ⊢ᵖ) (φ : Sub Q Ψ) (ts : Vec (Ψ ⊢ᵖ) n)
                 → sub-ps f θ (sub-ps g φ ts) ≡ sub-ps (λ w → sub-p f θ (g w)) φ ts
    sub-ps-sub-η f θ g φ []       = refl
    sub-ps-sub-η f θ g φ (t ∷ ts) = cong₂ _∷_ (sub-p-sub-η f θ g φ t) (sub-ps-sub-η f θ g φ ts)

--------------------------------------------------------------------------
-- equations as parameter terms

𝓅ⁿ : ℕ → Ctx
𝓅ⁿ zero    = ε
𝓅ⁿ (suc n) = 𝓅ⁿ n ∙ 𝓅

fin-mem : Fin n → 𝓅ⁿ n ∋ 𝓅
fin-mem zero    = here
fin-mem (suc k) = there (fin-mem k)

mutual
  emb : Th.Term sig n → 𝓅ⁿ n ⊢ᵖ
  emb (Th.var k)    = pvar (fin-mem k)
  emb (Th.pop o ts) = pop o (embs ts)

  embs : {m : ℕ} → Vec (Th.Term sig n) m → Vec (𝓅ⁿ n ⊢ᵖ) m
  embs []       = []
  embs (t ∷ ts) = emb t ∷ embs ts

sub-term : Sub (λ _ → Γ ⊢ᵖ) (𝓅ⁿ n) → Th.Term sig n → Γ ⊢ᵖ
sub-term σ l = sub-p (λ w → w) σ (emb l)

--------------------------------------------------------------------------
-- equational logic

syntax EqParam Γ t u = Γ ⊢ᵖ t ≈ u

syntax EqParams Γ ts us = Γ ⊢ᵖˢ ts ≈ us

mutual
  data EqParam (Γ : Ctx) : Γ ⊢ᵖ → Γ ⊢ᵖ → Set where
    ≈ᵖ-refl  : Γ ⊢ᵖ t ≈ t
    ≈ᵖ-sym   : Γ ⊢ᵖ t ≈ u → Γ ⊢ᵖ u ≈ t
    ≈ᵖ-trans : Γ ⊢ᵖ t ≈ u → Γ ⊢ᵖ u ≈ v → Γ ⊢ᵖ t ≈ v
    pop-cong : (o : Op) {ts us : Vec (Γ ⊢ᵖ) (ar o)} → Γ ⊢ᵖˢ ts ≈ us → Γ ⊢ᵖ pop o ts ≈ pop o us
    ax       : (e : Eq) (σ : Sub (λ _ → Γ ⊢ᵖ) (𝓅ⁿ (fv e))) → Γ ⊢ᵖ sub-term σ (lhs e) ≈ sub-term σ (rhs e)

  data EqParams (Γ : Ctx) : Vec (Γ ⊢ᵖ) n → Vec (Γ ⊢ᵖ) n → Set where
    []-cong : Γ ⊢ᵖˢ [] ≈ []
    ∷-cong  : Γ ⊢ᵖ t ≈ u → Γ ⊢ᵖˢ ts ≈ us → Γ ⊢ᵖˢ (t ∷ ts) ≈ (u ∷ us)

sub-p-sub-term-η : {P : Ty → Set} (f : P 𝓅 → Δ ⊢ᵖ) (θ : Sub P Γ) (σ : Sub (λ _ → Γ ⊢ᵖ) (𝓅ⁿ n)) (l : Th.Term sig n)
                 → sub-p f θ (sub-term σ l) ≡ sub-term (sub-map (sub-p f θ) σ) l
sub-p-sub-term-η f θ σ l = trans (sub-p-sub-η f θ (λ w → w) σ (emb l)) (sym (sub-p-map-η (λ w → w) (sub-p f θ) σ (emb l)))

wk-p-sub-term-η : (π : Δ ⊇ Γ) (σ : Sub (λ _ → Γ ⊢ᵖ) (𝓅ⁿ n)) (l : Th.Term sig n) → wk-p π (sub-term σ l) ≡ sub-term (sub-map (wk-p π) σ) l
wk-p-sub-term-η π σ l = trans (wk-p-sub-η π (λ w → w) σ (emb l)) (sym (sub-p-map-η (λ w → w) (wk-p π) σ (emb l)))

mutual
  wk-p-≈ : (π : Δ ⊇ Γ) → Γ ⊢ᵖ t ≈ u → Δ ⊢ᵖ wk-p π t ≈ wk-p π u
  wk-p-≈ π ≈ᵖ-refl         = ≈ᵖ-refl
  wk-p-≈ π (≈ᵖ-sym p)      = ≈ᵖ-sym (wk-p-≈ π p)
  wk-p-≈ π (≈ᵖ-trans p q)  = ≈ᵖ-trans (wk-p-≈ π p) (wk-p-≈ π q)
  wk-p-≈ π (pop-cong o ps) = pop-cong o (wk-ps-≈ π ps)
  wk-p-≈ π (ax e σ)        = subst₂ (EqParam _) (sym (wk-p-sub-term-η π σ (lhs e))) (sym (wk-p-sub-term-η π σ (rhs e))) (ax e (sub-map (wk-p π) σ))

  wk-ps-≈ : (π : Δ ⊇ Γ) → Γ ⊢ᵖˢ ts ≈ us → Δ ⊢ᵖˢ wk-ps π ts ≈ wk-ps π us
  wk-ps-≈ π []-cong      = []-cong
  wk-ps-≈ π (∷-cong p q) = ∷-cong (wk-p-≈ π p) (wk-ps-≈ π q)

module _ {P : Ty → Set} (f : P 𝓅 → Δ ⊢ᵖ) (θ : Sub P Γ) where

  mutual
    sub-p-≈ : Γ ⊢ᵖ t ≈ u → Δ ⊢ᵖ sub-p f θ t ≈ sub-p f θ u
    sub-p-≈ ≈ᵖ-refl         = ≈ᵖ-refl
    sub-p-≈ (≈ᵖ-sym p)      = ≈ᵖ-sym (sub-p-≈ p)
    sub-p-≈ (≈ᵖ-trans p q)  = ≈ᵖ-trans (sub-p-≈ p) (sub-p-≈ q)
    sub-p-≈ (pop-cong o ps) = pop-cong o (sub-ps-≈ ps)
    sub-p-≈ (ax e σ)        = subst₂ (EqParam _) (sym (sub-p-sub-term-η f θ σ (lhs e))) (sym (sub-p-sub-term-η f θ σ (rhs e))) (ax e (sub-map (sub-p f θ) σ))

    sub-ps-≈ : Γ ⊢ᵖˢ ts ≈ us → Δ ⊢ᵖˢ sub-ps f θ ts ≈ sub-ps f θ us
    sub-ps-≈ []-cong      = []-cong
    sub-ps-≈ (∷-cong p q) = ∷-cong (sub-p-≈ p) (sub-ps-≈ q)
\end{code}
