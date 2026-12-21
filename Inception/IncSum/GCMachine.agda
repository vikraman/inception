{-# OPTIONS --no-postfix-projections #-}

import Inception.IncSum.Syntax as Syntax using (Ty)
open import Inception.Param.Theory using (Theory)
module Inception.IncSum.GCMachine (𝕋 : Theory) (ℛ : Syntax.Ty 𝕋) where

open import Inception.IncSum.Syntax 𝕋
open import Inception.Prelude

open import Data.Empty using (⊥)
open import Data.Product using (proj₁; proj₂; _,_; _×_; Σ-syntax)
open import Data.Unit using (⊤; tt)
open import Data.Vec using (Vec; _∷_; [])

open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)

--------------------------------------------------------------------------

infixl 27 _·﹝_╎_╎_﹞
infixl 27 <_；_>∷_
infixl 27 _·_

--------------------------------------------------------------------------
-- environments

mutual

  data CStack : (Γ : Ctx) → (X : Ty) → Set where

    ◻ :        CStack ε ℛ

    <_；_>∷_ :  (Γ ∙ Y) ⊢ᶜ X → {π : Γ ⊇ Δ} → WkExt π → (K : CStack Δ X)
                ------------------------------------
                → CStack Γ Y

{-
  data OMVal : Ctx → Ty → Set where

    unit :
              -------------------
              OMVal Γ `𝟙

    pair :    (𝐕 : OMVal Γ X) → (𝐖 : OMVal Γ Y)
              -------------------------------------------------
              → OMVal Γ (X `× Y)

    inl :     (𝐕 : OMVal Γ X)
              -------------------------------------------------
              → OMVal Γ (X `+ Y)

    inr :     (𝐕 : OMVal Γ Y)
              -------------------------------------------------
              → OMVal Γ (X `+ Y)

    lam :     (M : (Γ ∙ X) ⊢ᶜ Y)
              ----------------------------------------------------
              → OMVal Γ (X `⇒ Y)

    var :     (i : Γ ∋ X)
              ----------------------------------------------------
              → OMVal Γ X

    param :   (c : ε ⊢ᵖ)
              ----------------------------------------------------
              → OMVal Γ `𝓅
-}


  data MEnv : Ctx → Set where

    ⋄ :
               --------------
               MEnv ε

    _·_ :      MEnv Γ → Γ ⊢ᵛ X
               ----------------------------------
               → MEnv (Γ ∙ X)

    _·﹝_╎_╎_﹞ :  MEnv Γ → (Γ ∙ `𝓅) ⊢ᶜ X → {π : Γ ⊇ Δ} → WkExt π → CStack Δ X
               ----------------------------------------------
               → MEnv (Γ ∙ `ℓ)

data CState : Set where

  ⟨_；_╎_╎_⟩ :  (γ : MEnv Γ) → (𝐖 : Γ ⊢ᵛ X) → {π : Γ ⊇ Δ} → WkExt π → (K : CStack Δ X)
             -----------------------------------------------------------------
             → CState

  ⟨_╎_╎_╎_⟩ :  (γ : MEnv Γ) → (M : Γ ⊢ᶜ X) → {π : Γ ⊇ Δ} → WkExt π → (K : CStack Δ X)
             -----------------------------------------------------------------
             → CState

data TermType : Ty → Set where

  is-unit-type : TermType `𝟙

  is-pair-type : TermType (X `× Y)

  is-sum-type : TermType (X `+ Y)

  is-func-type : TermType (X `⇒ Y)

data ValTerm : Val Γ X → Set where

  is-unit : ValTerm {Γ = Γ} unit

  is-param : {c : Γ ⊢ᵖ} → ValTerm {Γ = Γ} (param c)

  is-pair : (𝐕 : Val Γ X) → (𝐖 : Val Γ Y) → ValTerm (pair 𝐕 𝐖)

  is-inl : (𝐕 : Val Γ X) → ValTerm (inl {Y = Y} 𝐕)

  is-inr : (𝐕 : Val Γ Y) → ValTerm (inr {X = X} 𝐕)

  is-lam  : (M : (Γ ∙ X) ⊢ᶜ Y) → ValTerm (lam M)

{-
wk-omval : Γ ⊇ Δ → OMVal Δ X → OMVal Γ X
wk-omval π unit = unit
wk-omval π (pair 𝐕 𝐖) = pair (wk-omval π 𝐕) (wk-omval π 𝐖)
wk-omval π (inl 𝐕) = inl (wk-omval π 𝐕)
wk-omval π (inr 𝐕) = inr (wk-omval π 𝐕)
wk-omval π (lam M) = lam (wk-comp (wk-cong π) M)
wk-omval π (var i) = var (wk-mem π i)
wk-omval π (param c) = param c
-}

data MEnvExt : (π : Γ ⊇ Δ) → (γ : MEnv Γ) → (δ : MEnv Δ) → Set where

  menv-id : (γ : MEnv Γ) → MEnvExt wk-id γ γ

  menv-wk-omval : {π : Γ ⊇ Δ} → {γ : MEnv Γ} → {δ : MEnv Δ} → MEnvExt π γ δ → (𝐖 : Val Γ X)
                  → MEnvExt (wk-wk π) (γ · 𝐖) δ

  menv-wk-jump : {π : Γ ⊇ Δ} → {γ : MEnv Γ} → {δ : MEnv Δ} → MEnvExt π γ δ
                  → (M : (Γ ∙ `𝓅) ⊢ᶜ X) → {ρ : Γ ⊇ Ψ} → (r : WkExt ρ) → (K : CStack Ψ X)
                  → MEnvExt (wk-wk π) (γ ·﹝ M ╎ r ╎ K ﹞) δ


record WkExtSplit (Γ Ψ Δ : Ctx) : Set where
  field
    π-part₁ : Ψ ⊇ Δ
    π-part₂ : Γ ⊇ Ψ
    p-part₁ : WkExt π-part₁
    p-part₂ : WkExt π-part₂

open WkExtSplit

record DiamondSplit (Γ Ψ₁ Ψ₂ Δ : Ctx) : Set where
  field
    Ψ-merge : Ctx
    lhs-split : WkExtSplit Ψ-merge Ψ₁ Δ
    mid-split : WkExtSplit Γ Ψ-merge Δ
    rhs-split : WkExtSplit Ψ-merge Ψ₂ Δ

open DiamondSplit

max : {π₁ : Γ ⊇ Ψ₁} → WkExt π₁ → {ρ₁ : Ψ₁ ⊇ Δ} → WkExt ρ₁ → {π₂ : Γ ⊇ Ψ₂} → WkExt π₂ → {ρ₂ : Ψ₂ ⊇ Δ} → WkExt ρ₂ → Σ[ Ψ ∈ Ctx ] Σ[ π ∈ Γ ⊇ Ψ ] ((WkExt π) × (Ψ ⊇ Ψ₁) × (Ψ ⊇ Ψ₂) × (Σ[ ρ ∈ Ψ ⊇ Δ ] (WkExt ρ)))
max {Γ = Γ} {Δ = Γ} wkext-id wkext-id wkext-id wkext-id = Γ , wk-id , wkext-id , wk-id , wk-id , wk-id , wkext-id
max {Γ = Γ} {Δ = Γ} wkext-id wkext-id wkext-id (wkext-wk _) = Γ , wk-id , wkext-id , wk-id , wk-id , wk-id , wkext-id
max {Γ = Γ} {Δ = Γ} wkext-id wkext-id (wkext-wk _) wkext-id = Γ , wk-id , wkext-id , wk-id , wk-id , wk-id , wkext-id
max {Γ = Γ ∙ X} {Δ = Γ ∙ X} {π₁ = π₁} wkext-id {ρ₁ = ρ₁} wkext-id {π₂ = wk-wk π₂} (wkext-wk _) {ρ₂ = wk-wk ρ₂} (wkext-wk _) = ql (wk-absurd (Wk.wk-wk π₂) ρ₂) _
max {Γ = Γ} wkext-id (wkext-wk _) wkext-id wkext-id = Γ , wk-id , wkext-id , wk-id , wk-id , wk-id , wkext-id
max {Γ = Γ} wkext-id (wkext-wk r₁) wkext-id {ρ₂ = ρ₂} (wkext-wk r₂) = Γ , wk-id , wkext-id , wk-id , wk-id , Wk.wk-wk _ , wkext-wk r₁
max {Γ = Γ} {π₁ = π₁} wkext-id {ρ₁ = wk-wk ρ₁} (wkext-wk r₁) {π₂ = wk-wk π₂} (wkext-wk _) {ρ₂ = ρ₂} wkext-id = Γ , wk-id , wkext-id , wk-id , wk-wk π₂ , _ , wkext-wk r₁
max {Γ = Γ} wkext-id (wkext-wk r₁) {π₂ = wk-wk π₂} (wkext-wk _) (wkext-wk r₂) = Γ , wk-id , wkext-id , wk-id , wk-wk π₂ , _ , wkext-wk r₁
max {Γ = Γ} (wkext-wk _) wkext-id wkext-id wkext-id = Γ , wk-id , wkext-id , wk-id , wk-id , wk-id , wkext-id
max {Γ = Γ} {π₁ = wk-wk π₁} (wkext-wk p₁) wkext-id wkext-id (wkext-wk _) = Γ , wk-id , wkext-id , wk-wk π₁ , wk-id , wk-wk π₁ , wkext-wk p₁
max {Γ = Γ} {π₁ = wk-wk π₁} (wkext-wk _) (wkext-wk _) wkext-id wkext-id = Γ , wk-id , wkext-id , wk-wk π₁ , wk-id , wk-id , wkext-id
max {Γ = Γ} {π₁ = wk-wk π₁} (wkext-wk _) (wkext-wk r₁) wkext-id {ρ₂ = wk-wk ρ₂} (wkext-wk r₂) = Γ , wk-id , wkext-id , wk-wk π₁ , wk-id , wk-wk ρ₂ , wkext-wk r₂
max {Γ = Γ ∙ X} {Δ = Δ} {π₁ = wk-wk π₁} (wkext-wk p₁) wkext-id {π₂ = wk-wk π₂} (wkext-wk p₂) wkext-id = Γ , wk-wk wk-id , wkext-wk wkext-id , π₁ , π₂ , π₁ , p₁
max {Γ = Γ ∙ X} {π₁ = wk-wk π₁} (wkext-wk p₁) wkext-id {π₂ = wk-wk π₂} (wkext-wk p₂) (wkext-wk _) = Γ , wk-wk wk-id , wkext-wk wkext-id , π₁ , π₂ , π₁ , p₁
max {Γ = Γ ∙ X} {π₁ = wk-wk π₁} (wkext-wk p₁) (wkext-wk _) {π₂ = wk-wk π₂} (wkext-wk p₂) wkext-id = Γ , wk-wk wk-id , wkext-wk wkext-id , π₁ , π₂ , π₂ , p₂
max {Γ = Γ ∙ X} {π₁ = wk-wk π₁} (wkext-wk p₁) {ρ₁ = wk-wk ρ₁} (wkext-wk r₁) {π₂ = wk-wk π₂} (wkext-wk p₂) {ρ₂ = wk-wk ρ₂} (wkext-wk r₂) = Γ , wk-wk wk-id , wkext-wk wkext-id , π₁ , π₂ , wk-trans π₁ (wk-wk ρ₁) , wkext-trans p₁ (wkext-wk r₁)

wkext-split-id : WkExtSplit Γ Γ Γ
wkext-split-id {Γ = Γ} = record { π-part₁ = wk-id ; π-part₂ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-id }

diamond-split-id : DiamondSplit Γ Γ Γ Γ
diamond-split-id {Γ = Γ} = record { Ψ-merge = Γ ; lhs-split = wkext-split-id ; mid-split = wkext-split-id ; rhs-split = wkext-split-id }

squash : {Γ Ψ₁ Ψ₂ Δ : Ctx} → WkExtSplit Γ Ψ₁ Δ → WkExtSplit Γ Ψ₂ Δ → DiamondSplit Γ Ψ₁ Ψ₂ Δ
squash record { p-part₁ = wkext-id ; p-part₂ = wkext-id } record { p-part₁ = wkext-id ; p-part₂ = wkext-id } = diamond-split-id
squash record { p-part₁ = wkext-id ; p-part₂ = wkext-id } record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₄) } = diamond-split-id
squash record { p-part₁ = wkext-id ; p-part₂ = wkext-id } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = wkext-id } = diamond-split-id
squash record { p-part₁ = wkext-id ; p-part₂ = wkext-id } record { π-part₁ = wk-wk π₃ ; p-part₁ = (wkext-wk p-part₃) ; π-part₂ = wk-wk π₄ ; p-part₂ = (wkext-wk p-part₄) } = ql (wk-absurd wk-id (wk-trans π₃ (wk-wk π₄))) _
squash record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₂) } record { p-part₁ = wkext-id ; p-part₂ = wkext-id } = diamond-split-id
squash {Γ = Γ} {Ψ₁ = Ψ₁} record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₂) } record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₄) } =
   record { Ψ-merge = Ψ₁ ;
            lhs-split = wkext-split-id ;
            mid-split = record { π-part₁ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-wk p-part₂ } ;
            rhs-split = wkext-split-id }
squash {Γ = Γ ∙ X} {Ψ₁ = Ψ₁} record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₂) } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = wkext-id } =
  record { Ψ-merge = Γ ∙ X ;
           lhs-split = record { π-part₁ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-wk p-part₂ } ;
           mid-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₂ ; p-part₂ = wkext-id } ;
           rhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₂ ; p-part₂ = wkext-id } }
squash {Ψ₂ = Ψ₂ ∙ X} record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₂) } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = (wkext-wk p-part₄) } =
  record { Ψ-merge = Ψ₂ ∙ X ;
           lhs-split = record { π-part₁ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-wk p-part₃ } ;
           mid-split = record { p-part₁ = wkext-wk p-part₃ ; p-part₂ = wkext-wk p-part₄ } ;
           rhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₃ ; p-part₂ = wkext-id } }
squash record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = wkext-id } record { p-part₁ = wkext-id ; p-part₂ = wkext-id } = diamond-split-id
squash {Γ = Γ ∙ X} record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = wkext-id } record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₄) } =
  record { Ψ-merge = Γ ∙ X ;
           lhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id } ;
           mid-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id } ;
           rhs-split = record { π-part₁ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-wk p-part₁ } }
squash {Γ = Γ ∙ X} record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = wkext-id } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = wkext-id } =
  record { Ψ-merge = Γ ∙ X ;
           lhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id } ;
           mid-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id } ;
           rhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id } }
squash {Γ = Γ ∙ X} record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = wkext-id } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = (wkext-wk p-part₄) } =
  record { Ψ-merge = Γ ∙ X ;
           lhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id } ;
           mid-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id } ;
           rhs-split = record { p-part₁ = wkext-wk p-part₃ ; p-part₂ = wkext-wk p-part₄ } }
squash {Γ = Γ ∙ X} record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = (wkext-wk p-part₂) } record { p-part₁ = wkext-id ; p-part₂ = wkext-id } =
  record { Ψ-merge = Γ ∙ X ;
           lhs-split = record { p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-wk p-part₂ } ;
           mid-split = record { π-part₁ = wk-id ; π-part₂ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-id } ;
           rhs-split = record { π-part₁ = wk-id ; π-part₂ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-id } }
squash {Ψ₁ = Ψ₁ ∙ X} record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = (wkext-wk p-part₂) } record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₄) } =
  record { Ψ-merge = Ψ₁ ∙ X ;
           lhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id } ;
           mid-split = record { p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-wk p-part₂ } ;
           rhs-split = record { π-part₁ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-wk p-part₁ } }
squash {Γ = Γ ∙ X} record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = (wkext-wk p-part₂) } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = wkext-id } =
  record { Ψ-merge = Γ ∙ X ;
           lhs-split = record { p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-wk p-part₂ } ;
           mid-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₃ ; p-part₂ = wkext-id } ;
           rhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₃ ; p-part₂ = wkext-id } }
squash record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = (wkext-wk p-part₂) } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = (wkext-wk p-part₄) } =
  let
    IH = squash record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = p-part₂ } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = p-part₄ }
  in
  record
   { lhs-split = lhs-split IH ;
     mid-split = record { π-part₁ = π-part₁ (mid-split IH) ;
                          π-part₂ = wk-wk (π-part₂ (mid-split IH)) ;
                          p-part₁ = WkExtSplit.p-part₁ (mid-split IH) ;
                          p-part₂ = wkext-wk (WkExtSplit.p-part₂ (mid-split IH))} ;
     rhs-split = rhs-split IH }


record MEnvExtSplit {Γ Ψ Δ : Ctx} (γ : MEnv Γ) (ψ : MEnv Ψ) (δ : MEnv Δ) : Set where
  field
    π-part₁ : Ψ ⊇ Δ
    π-part₂ : Γ ⊇ Ψ
    p-part₁ : WkExt π-part₁
    p-part₂ : WkExt π-part₂
    m-part₁ : MEnvExt π-part₁ ψ δ
    m-part₂ : MEnvExt π-part₂ γ ψ

open MEnvExtSplit

record MEnvDiamondSplit {Γ Ψ₁ Ψ₂ Δ : Ctx} (γ : MEnv Γ) (ψ₁ : MEnv Ψ₁) (ψ₂ : MEnv Ψ₂) (δ : MEnv Δ) : Set where
  field
    Ψ-merge : Ctx
    ψ-merge : MEnv Ψ-merge
    lhs-split : MEnvExtSplit ψ-merge ψ₁ δ
    mid-split : MEnvExtSplit γ ψ-merge δ
    rhs-split : MEnvExtSplit ψ-merge ψ₂ δ

open MEnvDiamondSplit

menvext-split-id : {γ : MEnv Γ} → MEnvExtSplit γ γ γ
menvext-split-id {Γ = Γ} {γ = γ} = record { π-part₁ = wk-id ; π-part₂ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-id ; m-part₁ = menv-id γ ; m-part₂ = menv-id γ }

menv-diamond-split-id : {γ : MEnv Γ} → MEnvDiamondSplit γ γ γ γ
menv-diamond-split-id {Γ = Γ} {γ = γ} = record { Ψ-merge = Γ ; lhs-split = menvext-split-id ; mid-split = menvext-split-id ; rhs-split = menvext-split-id }

squash-env : {Γ Ψ₁ Ψ₂ Δ : Ctx} → {γ : MEnv Γ} {ψ₁ : MEnv Ψ₁} {ψ₂ : MEnv Ψ₂} {δ : MEnv Δ} → MEnvExtSplit γ ψ₁ δ → MEnvExtSplit γ ψ₂ δ → MEnvDiamondSplit γ ψ₁ ψ₂ δ
squash-env record { p-part₁ = wkext-id ; p-part₂ = wkext-id ; m-part₁ = menv-id _ ; m-part₂ = menv-id _ } record { p-part₁ = wkext-id ; p-part₂ = wkext-id ; m-part₁ = menv-id _ ; m-part₂ = menv-id _ } = menv-diamond-split-id
squash-env record { p-part₁ = wkext-id ; p-part₂ = wkext-id ; m-part₁ = menv-id _ ; m-part₂ = menv-id _ } record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₄) ; m-part₁ = menv-id _ ; m-part₂ = m-part₄ } = menv-diamond-split-id
squash-env record { p-part₁ = wkext-id ; p-part₂ = wkext-id ; m-part₁ = menv-id _ ; m-part₂ = menv-id _ } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = wkext-id ; m-part₁ = m-part₃ ; m-part₂ = menv-id _ } = menv-diamond-split-id
squash-env record { p-part₁ = wkext-id ; p-part₂ = wkext-id ; m-part₁ = menv-id _ ; m-part₂ = menv-id _ } record { π-part₁ = wk-wk π₃ ; p-part₁ = (wkext-wk p-part₃) ; π-part₂ = wk-wk π₄ ; p-part₂ = (wkext-wk p-part₄) ; m-part₁ = m-part₃ ; m-part₂ = m-part₄ } = ql (wk-absurd wk-id (wk-trans π₃ (wk-wk π₄))) _
squash-env record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = menv-id _ } record { p-part₁ = wkext-id ; p-part₂ = wkext-id ; m-part₁ = menv-id _ ; m-part₂ = menv-id _ } = menv-diamond-split-id
squash-env {Γ = Γ} {Ψ₁ = Ψ₁} record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = menv-id _ ; m-part₂ = m-part₂ } record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₄) ; m-part₁ = menv-id _ ; m-part₂ = m-part₄ } =
   record { Ψ-merge = Ψ₁ ;
            lhs-split = menvext-split-id ;
            mid-split = record { π-part₁ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-wk p-part₂ ; m-part₁ = menv-id _ ; m-part₂ = m-part₂ } ;
            rhs-split = menvext-split-id }
squash-env {Γ = Γ ∙ X} {Ψ₁ = Ψ₁} record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = menv-id _ ; m-part₂ = m-part₂ } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = wkext-id ; m-part₁ = m-part₃ ; m-part₂ = menv-id _ } =
  record { Ψ-merge = Γ ∙ X ;
           lhs-split = record { π-part₁ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-wk p-part₂ ; m-part₁ = menv-id _ ; m-part₂ = m-part₂ } ;
           mid-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₂ ; p-part₂ = wkext-id ; m-part₁ = m-part₂ ; m-part₂ = menv-id _ } ;
           rhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₂ ; p-part₂ = wkext-id ; m-part₁ = m-part₂ ; m-part₂ = menv-id _ } }
squash-env {Ψ₂ = Ψ₂ ∙ X} record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = menv-id _ ; m-part₂ = m-part₂ } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = (wkext-wk p-part₄) ; m-part₁ = m-part₃ ; m-part₂ = m-part₄ } =
  record { Ψ-merge = Ψ₂ ∙ X ;
           lhs-split = record { π-part₁ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-wk p-part₃ ; m-part₁ = menv-id _ ; m-part₂ = m-part₃ } ;
           mid-split = record { p-part₁ = wkext-wk p-part₃ ; p-part₂ = wkext-wk p-part₄ ; m-part₁ = m-part₃ ; m-part₂ = m-part₄ } ;
           rhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₃ ; p-part₂ = wkext-id ; m-part₁ = m-part₃ ; m-part₂ = menv-id _ } }
squash-env record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = menv-id _ } record { p-part₁ = wkext-id ; p-part₂ = wkext-id ; m-part₁ = menv-id _ ; m-part₂ = menv-id _ } = menv-diamond-split-id
squash-env {Γ = Γ ∙ X} record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = menv-id _ } record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₄) ; m-part₁ = menv-id _ ; m-part₂ = m-part₄ } =
  record { Ψ-merge = Γ ∙ X ;
           lhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = menv-id _ } ;
           mid-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = menv-id _ } ;
           rhs-split = record { π-part₁ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-wk p-part₁ ; m-part₁ = menv-id _ ; m-part₂ = m-part₁ } }
squash-env {Γ = Γ ∙ X} record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = menv-id _ } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = wkext-id ; m-part₁ = m-part₃ ; m-part₂ = menv-id _ } =
  record { Ψ-merge = Γ ∙ X ;
           lhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = menv-id _ } ;
           mid-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = menv-id _ } ;
           rhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = menv-id _ } }
squash-env {Γ = Γ ∙ X} record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = menv-id _ } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = (wkext-wk p-part₄) ; m-part₁ = m-part₃ ; m-part₂ = m-part₄ } =
  record { Ψ-merge = Γ ∙ X ;
           lhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = menv-id _ } ;
           mid-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = menv-id _ } ;
           rhs-split = record { p-part₁ = wkext-wk p-part₃ ; p-part₂ = wkext-wk p-part₄ ; m-part₁ = m-part₃ ; m-part₂ = m-part₄ } }
squash-env {Γ = Γ ∙ X} record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = m-part₁ ; m-part₂ = m-part₂ } record { p-part₁ = wkext-id ; p-part₂ = wkext-id ;  m-part₁ = menv-id _ ; m-part₂ = menv-id _ } =
  record { Ψ-merge = Γ ∙ X ;
           lhs-split = record { p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-wk p-part₂ ; m-part₁ = m-part₁ ; m-part₂ = m-part₂ } ;
           mid-split = record { π-part₁ = wk-id ; π-part₂ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-id ; m-part₁ = menv-id _ ; m-part₂ = menv-id _ } ;
           rhs-split = record { π-part₁ = wk-id ; π-part₂ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-id ; m-part₁ = menv-id _ ; m-part₂ = menv-id _ } }
squash-env {Ψ₁ = Ψ₁ ∙ X} record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = m-part₁ ; m-part₂ = m-part₂ } record { p-part₁ = wkext-id ; p-part₂ = (wkext-wk p-part₄) ; m-part₁ = menv-id _ ; m-part₂ = m-part₄ } =
  record { Ψ-merge = Ψ₁ ∙ X ;
           lhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-id ; m-part₁ = m-part₁ ; m-part₂ = menv-id _ } ;
           mid-split = record { p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-wk p-part₂ ; m-part₁ = m-part₁ ; m-part₂ = m-part₂ } ;
           rhs-split = record { π-part₁ = wk-id ; p-part₁ = wkext-id ; p-part₂ = wkext-wk p-part₁ ; m-part₁ = menv-id _ ; m-part₂ = m-part₁ } }
squash-env {Γ = Γ ∙ X} record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = m-part₁ ; m-part₂ = m-part₂ } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = wkext-id ; m-part₁ = m-part₃ ; m-part₂ = menv-id _ } =
  record { Ψ-merge = Γ ∙ X ;
           lhs-split = record { p-part₁ = wkext-wk p-part₁ ; p-part₂ = wkext-wk p-part₂ ; m-part₁ = m-part₁ ; m-part₂ = m-part₂ } ;
           mid-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₃ ; p-part₂ = wkext-id ; m-part₁ = m-part₃ ; m-part₂ = menv-id _ } ;
           rhs-split = record { π-part₂ = wk-id ; p-part₁ = wkext-wk p-part₃ ; p-part₂ = wkext-id ; m-part₁ = m-part₃ ; m-part₂ = menv-id _ } }

squash-env record { π-part₁ = _ ; π-part₂ = _ ; p-part₁ = (wkext-wk p-part₁) ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = m-part₁ ; m-part₂ = (menv-wk-omval m-part₂ 𝐖) } record { π-part₁ = _ ; π-part₂ = _ ; p-part₁ = (wkext-wk p-part₃) ; p-part₂ = (wkext-wk p-part₄) ; m-part₁ = m-part₃ ; m-part₂ = (menv-wk-omval m-part₄ 𝐖₁) } =
  let
    IH = squash-env record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = p-part₂ ; m-part₁ = m-part₁ ; m-part₂ = m-part₂ } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = p-part₄ ; m-part₁ = m-part₃ ; m-part₂ = m-part₄ }
  in
  record
   { lhs-split = lhs-split IH ;
     mid-split = record { π-part₁ = π-part₁ (mid-split IH) ;
                          π-part₂ = wk-wk (π-part₂ (mid-split IH)) ;
                          p-part₁ = MEnvExtSplit.p-part₁ (mid-split IH) ;
                          p-part₂ = WkExt.wkext-wk (MEnvExtSplit.p-part₂ (mid-split IH)) ;
                          m-part₁ = MEnvExtSplit.m-part₁ (mid-split IH) ;
                          m-part₂ = menv-wk-omval (MEnvExtSplit.m-part₂ (mid-split IH)) 𝐖 } ;
     rhs-split = rhs-split IH }
squash-env record { π-part₁ = _ ; π-part₂ = _ ; p-part₁ = (wkext-wk p-part₁) ; p-part₂ = (wkext-wk p-part₂) ; m-part₁ = m-part₁ ; m-part₂ = (menv-wk-jump m-part₂ M r K) } record { π-part₁ = _ ; π-part₂ = _ ; p-part₁ = (wkext-wk p-part₃) ; p-part₂ = (wkext-wk p-part₄) ; m-part₁ = m-part₃ ; m-part₂ = (menv-wk-jump m-part₄ M₁ r₁ K₁) } =
  let
    IH = squash-env record { p-part₁ = (wkext-wk p-part₁) ; p-part₂ = p-part₂ ; m-part₁ = m-part₁ ; m-part₂ = m-part₂ } record { p-part₁ = (wkext-wk p-part₃) ; p-part₂ = p-part₄ ; m-part₁ = m-part₃ ; m-part₂ = m-part₄ }
  in
  record
   { lhs-split = lhs-split IH ;
     mid-split = record { π-part₁ = π-part₁ (mid-split IH) ;
                          π-part₂ = wk-wk (π-part₂ (mid-split IH)) ;
                          p-part₁ = MEnvExtSplit.p-part₁ (mid-split IH) ;
                          p-part₂ = WkExt.wkext-wk (MEnvExtSplit.p-part₂ (mid-split IH)) ;
                          m-part₁ = MEnvExtSplit.m-part₁ (mid-split IH) ;
                          m-part₂ = menv-wk-jump (MEnvExtSplit.m-part₂ (mid-split IH)) M r K } ;
     rhs-split = rhs-split IH }


gc : (γ : MEnv Γ) → {π : Γ ⊇ Δ} → WkExt π → Σ[ δ ∈ MEnv Δ ] (MEnvExt π γ δ)
gc ⋄ wkext-id = ⋄ , menv-id ⋄
gc (γ · 𝐖) wkext-id = γ · 𝐖 , menv-id (γ · 𝐖)
gc (γ · _) (wkext-wk p) = let IH = gc γ p in proj₁ IH , menv-wk-omval (proj₂ IH) _
gc (γ ·﹝ M ╎ p ╎ K ﹞) wkext-id = γ ·﹝ M ╎ p ╎ K ﹞ , menv-id (γ ·﹝ M ╎ p ╎ K ﹞)
gc (γ ·﹝ M ╎ p ╎ K ﹞) (wkext-wk p₁) = let IH = gc γ p₁ in proj₁ IH , menv-wk-jump (proj₂ IH) M p K

lookup : Γ ∋ X → MEnv Γ → Val Γ X
lookup here (γ · 𝐖) = wk-val (wk-wk wk-id) 𝐖
lookup here (γ ·﹝ 𝐖 ╎ π ╎ K ﹞) = var here
lookup (there x) (γ · 𝐖) = wk-val (wk-wk wk-id) (lookup x γ)
lookup (there x) (γ ·﹝ 𝐖 ╎ π ╎ K ﹞) = wk-val (wk-wk wk-id) (lookup x γ)

gc-menvext : (γ : MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → MEnvExt π γ (proj₁ (gc γ p))
gc-menvext ⋄ {π = wk-ε} wkext-id = menv-id ⋄
gc-menvext (γ · x) {π = wk-cong π} wkext-id = menv-id (γ · x)
gc-menvext (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) {π = wk-cong π} wkext-id = menv-id (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞)
gc-menvext (γ · x) {π = wk-wk π} (wkext-wk p) = menv-wk-omval (gc-menvext γ p) x
gc-menvext (γ ·﹝ M ╎ r ╎ K ﹞) {π = wk-wk π} (wkext-wk p) = menv-wk-jump (gc-menvext γ p) M r K

record EvalGC {Γ Δ : Ctx} (γ : MEnv Γ) {π : Γ ⊇ Δ} (p : WkExt π) (X : Ty) : Set where
  field
    Ψ-gc : Ctx
    ψ-gc : MEnv Ψ-gc
    split : MEnvExtSplit γ ψ-gc (proj₁ (gc γ p))
    -- TODO: remove menvext (included in above)
    menvext : MEnvExt (π-part₂ split) γ ψ-gc
    result : Val Ψ-gc X

open EvalGC

lookup-gc : (γ : MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → Γ ∋ X → EvalGC γ p X

lookup-gc {Γ = Γ} γ wkext-id i =
  record { Ψ-gc = Γ ;
           ψ-gc = γ ;
           split = record { π-part₁ = wk-id ;
                            π-part₂ = wk-id ;
                            p-part₁ = wkext-id ;
                            p-part₂ = wkext-id ;
                            m-part₁ = gc-menvext γ WkExt.wkext-id ;
                            m-part₂ = menv-id γ } ;
           menvext = menv-id γ ;
           result = lookup i γ }

lookup-gc {Δ = Δ} (γ · unit) {π = wk-wk π} (wkext-wk wx) here =
  record { ψ-gc = proj₁ (gc γ wx) ;
           split = record { π-part₁ = wk-id ;
                            π-part₂ = wk-wk π ;
                            p-part₁ = wkext-id ;
                            p-part₂ = wkext-wk wx ;
                            m-part₁ = menv-id (proj₁ (gc γ wx)) ;
                            m-part₂ = menv-wk-omval (gc-menvext γ wx) unit } ;
           menvext = menv-wk-omval (gc-menvext γ wx) unit ;
           result = unit }
lookup-gc (γ · pair 𝐕 𝐖) {π = wk-wk π} (wkext-wk wx) here =
  record { ψ-gc = γ ;
           split = record { π-part₁ = π ;
                            π-part₂ = wk-wk wk-id ;
                            p-part₁ = wx ;
                            p-part₂ = wkext-wk wkext-id ;
                            m-part₁ = gc-menvext γ wx ;
                            m-part₂ = menv-wk-omval (menv-id γ) (pair 𝐕 𝐖) } ;
           menvext = menv-wk-omval (menv-id γ) (pair 𝐕 𝐖) ;
           result = pair 𝐕 𝐖 }
lookup-gc (γ · lam M) {π = wk-wk π} (wkext-wk wx) here =
  record { ψ-gc = γ ;
           split = record { π-part₁ = π ;
                            π-part₂ = wk-wk wk-id ;
                            p-part₁ = wx ;
                            p-part₂ = wkext-wk wkext-id ;
                            m-part₁ = gc-menvext γ wx ;
                            m-part₂ = menv-wk-omval (menv-id γ) (lam M) } ;
           menvext = menv-wk-omval (menv-id γ) (lam M) ;
           result = lam M }
lookup-gc (γ · var i) {π = wk-wk π} (wkext-wk wx) here =
  let
    IH = lookup-gc γ wx i
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-omval (m-part₂ (split IH)) (var i) } ;
           menvext = menv-wk-omval (menvext IH) (var i) ;
           result = result IH }
lookup-gc (γ · (param c)) {π = wk-wk π} (wkext-wk wx) here =
  record { ψ-gc = γ ;
           split = record { π-part₁ = π ;
                            π-part₂ = wk-wk wk-id ;
                            p-part₁ = wx ;
                            p-part₂ = wkext-wk wkext-id ;
                            m-part₁ = gc-menvext γ wx ;
                            m-part₂ = menv-wk-omval (menv-id γ) (param c) } ;
           menvext = menv-wk-omval (menv-id γ) (param c) ;
           result = param c }
lookup-gc (γ · (inl 𝐕)) {π = wk-wk π} (wkext-wk wx) here =
  record { ψ-gc = γ ;
           split = record { π-part₁ = π ;
                            π-part₂ = wk-wk wk-id ;
                            p-part₁ = wx ;
                            p-part₂ = wkext-wk wkext-id ;
                            m-part₁ = gc-menvext γ wx ;
                            m-part₂ = menv-wk-omval (menv-id γ) (inl 𝐕) } ;
           menvext = menv-wk-omval (menv-id γ) (inl 𝐕) ;
           result = inl 𝐕 }
lookup-gc (γ · (inr 𝐕)) {π = wk-wk π} (wkext-wk wx) here =
  record { ψ-gc = γ ;
           split = record { π-part₁ = π ;
                            π-part₂ = wk-wk wk-id ;
                            p-part₁ = wx ;
                            p-part₂ = wkext-wk wkext-id ;
                            m-part₁ = gc-menvext γ wx ;
                            m-part₂ = menv-wk-omval (menv-id γ) (inr 𝐕) } ;
           menvext = menv-wk-omval (menv-id γ) (inr 𝐕) ;
           result = inr 𝐕 }
lookup-gc (γ · (param c)) {π = wk-wk π} (wkext-wk wx) (there i) =
  let
    IH = lookup-gc γ wx i
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-omval (m-part₂ (split IH)) (param c) } ;
           menvext = menv-wk-omval (menvext IH) (param c) ;
           result = result IH }
lookup-gc (γ · unit) {π = wk-wk π} (wkext-wk wx) (there i) =
  let
    IH = lookup-gc γ wx i
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-omval (m-part₂ (split IH)) unit } ;
           menvext = menv-wk-omval (menvext IH) unit ;
           result = result IH }
lookup-gc (γ · pair 𝐕 𝐖) {π = wk-wk π} (wkext-wk wx) (there i) =
  let
    IH = lookup-gc γ wx i
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-omval (m-part₂ (split IH)) (pair 𝐕 𝐖) } ;
           menvext = menv-wk-omval (menvext IH) (pair 𝐕 𝐖) ;
           result = result IH }
lookup-gc (γ · inl 𝐕) {π = wk-wk π} (wkext-wk wx) (there i) =
  let
    IH = lookup-gc γ wx i
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-omval (m-part₂ (split IH)) (inl 𝐕) } ;
           menvext = menv-wk-omval (menvext IH) (inl 𝐕) ;
           result = result IH }
lookup-gc (γ · inr 𝐕) {π = wk-wk π} (wkext-wk wx) (there i) =
  let
    IH = lookup-gc γ wx i
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-omval (m-part₂ (split IH)) (inr 𝐕) } ;
           menvext = menv-wk-omval (menvext IH) (inr 𝐕) ;
           result = result IH }
lookup-gc (γ · lam M) {π = wk-wk π} (wkext-wk wx) (there i) =
  let
    IH = lookup-gc γ wx i
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-omval (m-part₂ (split IH)) (lam M) } ;
           menvext = menv-wk-omval (menvext IH) (lam M) ;
           result = result IH }
lookup-gc (γ · var i₂) {π = wk-wk π} (wkext-wk wx) (there i) =
  let
    IH = lookup-gc γ wx i
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-omval (m-part₂ (split IH)) (var i₂) } ;
           menvext = menv-wk-omval (menvext IH) (var i₂) ;
           result = result IH }
lookup-gc (γ ·﹝ M ╎ wx ╎ K ﹞) {π = π} (wkext-wk wx₁) here =
  record { ψ-gc = γ ·﹝ M ╎ wx ╎ K ﹞ ;
           split = record { π-part₂ = wk-id ;
                            p-part₁ = wkext-wk wx₁ ;
                            p-part₂ = wkext-id ;
                            m-part₁ = gc-menvext (γ ·﹝ M ╎ wx ╎ K ﹞) (WkExt.wkext-wk wx₁) ;
                            m-part₂ = menv-id (γ ·﹝ M ╎ wx ╎ K ﹞) } ;
           menvext = menv-id (γ ·﹝ M ╎ wx ╎ K ﹞) ;
           result = var here }
lookup-gc (γ ·﹝ M ╎ wx ╎ K ﹞) (wkext-wk wx₁) (there i) =
  let
    IH = lookup-gc γ wx₁ i
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-jump (m-part₂ (split IH)) M wx K } ;
           menvext = menv-wk-jump (menvext IH) M wx K ;
           result = result IH }

mutual
{-
  close-vec : (γ : MEnv Γ) → {n : ℕ} → (v : Vec (Param Γ) n) → Vec (Param ε) n
  close-vec ⋄ v = v
  close-vec (γ · x) [] = []
  close-vec (γ · x) (t ∷ v) = close-param (γ · x) t ∷ close-vec (γ · x) v
  close-vec (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) [] = []
  close-vec (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (t ∷ v) = close-param (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) t ∷ close-vec (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) v
-}

  close-vec : (γ : MEnv Γ) → {n : ℕ} → (v : Vec (Param Γ) n) → Vec (Param ε) n
  close-vec γ [] = []
  close-vec γ (t ∷ v) = close-param γ t ∷ close-vec γ v

  close-param : (γ : MEnv Γ) → Param Γ → Param ε
  close-param ⋄ (pop o x) = Param.pop o x
  close-param (γ · x) (pvar (there i)) = close-param γ (Param.pvar i)
  close-param (γ · Syntax.var i) (pvar here) = close-param γ (Param.pvar i)
  close-param (γ · Syntax.param t) (pvar here) = close-param γ t
  close-param (γ · x) (pop o x₁) = pop o (close-vec (γ · x) x₁)
  close-param (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (pvar (there i)) = close-param γ (Param.pvar i)
  close-param (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (pop o x₃) = pop o (close-vec (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) x₃)

lookup-param : (γ : MEnv Γ) → (i : Γ ∋ `𝓅) → ε ⊢ᵖ
lookup-param ⋄ ()
lookup-param (γ · x) (there i) = lookup-param γ i
lookup-param (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (there i) = lookup-param γ i
lookup-param (γ · Syntax.var i) here = lookup-param γ i
lookup-param (γ · Syntax.param t) here = close-param γ t

eval-p : MEnv Γ → Γ ⊢ᵛ `𝓅 → ε ⊢ᵛ `𝓅
eval-p γ (Syntax.var i) = param (lookup-param γ i)
eval-p γ (Syntax.param t) = param (close-param γ t)

eval : MEnv Γ → Γ ⊢ᵛ X → Val Γ X
eval γ (var i) = lookup i γ
eval γ (lam M) = lam M
eval γ (pair V W) = pair (eval γ V) (eval γ W)
eval γ unit = unit
eval γ (inl V) = inl (eval γ V)
eval γ (inr V) = inr (eval γ V)
eval γ (param t) = param t

eval-gc : (γ : MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → Γ ⊢ᵛ X → EvalGC γ p X
eval-gc γ wx (var i) = lookup-gc γ wx i
eval-gc γ {π = π} wx (lam M) =
  record { ψ-gc = γ ;
           split = record { π-part₁ = π ;
                            π-part₂ = wk-id ;
                            p-part₁ = wx ;
                            p-part₂ = wkext-id ;
                            m-part₁ = gc-menvext γ wx ;
                            m-part₂ = menv-id γ } ;
           menvext = menv-id γ ;
           result = lam M }
eval-gc γ wx (pair V W) =
  let
    IH₁ = eval-gc γ wx V
    IH₂ = eval-gc γ wx W
    m = squash-env (split IH₁) (split IH₂)
    s = mid-split m
  in
  record { ψ-gc = ψ-merge m ;
           split = mid-split m;
           menvext = m-part₂ (mid-split m) ;
           result = pair (wk-val (π-part₂ (lhs-split m)) (result IH₁)) (wk-val (π-part₂ (rhs-split m)) (result IH₂)) }
eval-gc {Δ = Δ} γ wkext-id unit =
  record { ψ-gc = γ ;
           split = record { π-part₁ = wk-id ;
                            π-part₂ = wk-id ;
                            p-part₁ = wkext-id ;
                            p-part₂ = wkext-id ;
                            m-part₁ = gc-menvext γ WkExt.wkext-id ;
                            m-part₂ = menv-id γ } ;
           menvext = menv-id γ ;
           result = unit }
eval-gc {Δ = Δ} γ wkext-id (inl V) =
  let
    IH = eval-gc {Δ = Δ} γ wkext-id V
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = π-part₂ (split IH) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = p-part₂ (split IH) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = m-part₂ (split IH) } ;
           menvext = m-part₂ (split IH) ;
           result = inl (result IH) }
eval-gc {Δ = Δ} γ wkext-id (inr V) =
  let
    IH = eval-gc {Δ = Δ} γ wkext-id V
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = π-part₂ (split IH) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = p-part₂ (split IH) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = m-part₂ (split IH) } ;
           menvext = m-part₂ (split IH) ;
           result = inr (result IH) }
eval-gc {Δ = Δ} γ wkext-id (param t) =
  record { ψ-gc = γ ;
           split = record { π-part₁ = wk-id ;
                            π-part₂ = wk-id ;
                            p-part₁ = wkext-id ;
                            p-part₂ = wkext-id ;
                            m-part₁ = gc-menvext γ WkExt.wkext-id ;
                            m-part₂ = menv-id γ } ;
           menvext = menv-id γ ;
           result = param t }
eval-gc {Δ = Δ} (γ · 𝐖) (wkext-wk wx) unit =
  let
    IH = eval-gc γ wx unit
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-omval (m-part₂ (split IH)) 𝐖 } ;
           menvext = menv-wk-omval (menvext IH) 𝐖 ;
           result = unit }
eval-gc {Δ = Δ} (γ · 𝐖) (wkext-wk wx) (inl V) =
  let
    IH = eval-gc {Δ = Δ} (γ · 𝐖) (wkext-wk wx) V
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = π-part₂ (split IH) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = p-part₂ (split IH) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = m-part₂ (split IH) } ;
           menvext = m-part₂ (split IH) ;
           result = inl (result IH) }
eval-gc {Δ = Δ} (γ · 𝐖) (wkext-wk wx) (inr V) =
  let
    IH = eval-gc {Δ = Δ} (γ · 𝐖) (wkext-wk wx) V
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = π-part₂ (split IH) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = p-part₂ (split IH) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = m-part₂ (split IH) } ;
           menvext = m-part₂ (split IH) ;
           result = inr (result IH) }
eval-gc {Δ = Δ} (γ · 𝐖) (wkext-wk wx) (param t) =
  record { ψ-gc = γ · 𝐖 ;
           split = record { π-part₁ = _ ;
                            π-part₂ = _ ;
                            p-part₁ = WkExt.wkext-wk wx ;
                            p-part₂ = WkExt.wkext-id ;
                            m-part₁ = menv-wk-omval (gc-menvext γ wx) 𝐖 ;
                            m-part₂ = menv-id (γ · 𝐖) } ;
           menvext = menv-id (γ · 𝐖) ;
           result = param t }
eval-gc {Δ = Δ} (γ ·﹝ M ╎ p ╎ K ﹞) (wkext-wk wx) unit =
  let
    IH = eval-gc γ wx unit
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-jump (m-part₂ (split IH)) M p K } ;
           menvext = menv-wk-jump (menvext IH) M p K ;
           result = unit }
eval-gc {Δ = Δ} (γ ·﹝ M ╎ p ╎ K ﹞) (wkext-wk wx) (inl V) =
  let
    IH = eval-gc {Δ = Δ} (γ ·﹝ M ╎ p ╎ K ﹞) (wkext-wk wx) V
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = π-part₂ (split IH) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = p-part₂ (split IH) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = m-part₂ (split IH) } ;
           menvext = m-part₂ (split IH) ;
           result = inl (result IH) }
eval-gc {Δ = Δ} (γ ·﹝ M ╎ p ╎ K ﹞) (wkext-wk wx) (inr V) =
  let
    IH = eval-gc {Δ = Δ} (γ ·﹝ M ╎ p ╎ K ﹞) (wkext-wk wx) V
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = π-part₂ (split IH) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = p-part₂ (split IH) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = m-part₂ (split IH) } ;
           menvext = m-part₂ (split IH) ;
           result = inr (result IH) }
eval-gc {Δ = Δ} (γ ·﹝ M ╎ p ╎ K ﹞) (wkext-wk wx) (param t) =
  record { ψ-gc = γ ·﹝ M ╎ p ╎ K ﹞ ;
           split = record { π-part₁ = _ ;
                            π-part₂ = _ ;
                            p-part₁ = wkext-wk wx ;
                            p-part₂ = wkext-id ;
                            m-part₁ = menv-wk-jump (gc-menvext γ wx) M p K ;
                            m-part₂ = menv-id (γ ·﹝ M ╎ p ╎ K ﹞) } ;
           menvext = menv-id (γ ·﹝ M ╎ p ╎ K ﹞) ;
           result = param t }

--------------------------------------------------------------------------

lookup-label : Γ ∋ `ℓ → Val ε `𝓅 → MEnv Γ → CState
lookup-label here V (γ · Syntax.var i) = lookup-label i V γ
lookup-label here V (γ ·﹝ M ╎ p ╎ K ﹞) = ⟨ γ · wk-val wk-emp V ╎ M ╎ wkext-wk p ╎ K ⟩
lookup-label (there i) V (γ · x) = lookup-label i V γ
lookup-label (there i) V (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) = lookup-label i V γ

eval-jump : Γ ⊢ᵛ `ℓ → Γ ⊢ᵛ `𝓅 → MEnv Γ → CState
eval-jump (var i) V γ = lookup-label i (eval-p γ V) γ

--------------------------------------------------------------------------

wk-val-term : (π : Γ ⊇ Δ) → {𝐖 : Val Δ X} → (ValTerm 𝐖) → (ValTerm (wk-val π 𝐖))
wk-val-term wk-ε is-unit = is-unit
wk-val-term wk-ε (is-inl 𝐕) = is-inl (wk-val Wk.wk-ε 𝐕)
wk-val-term wk-ε (is-inr 𝐕) = is-inr (wk-val Wk.wk-ε 𝐕)
wk-val-term wk-ε is-param = is-param
wk-val-term wk-ε (is-pair 𝐕 𝐖) = is-pair (wk-val Wk.wk-ε 𝐕) (wk-val Wk.wk-ε 𝐖)
wk-val-term wk-ε (is-lam M) = is-lam (wk-comp (wk-cong Wk.wk-ε) M)
wk-val-term (wk-cong π) is-unit = is-unit
wk-val-term (wk-cong π) (is-inl 𝐕) = is-inl (wk-val (Wk.wk-cong π) 𝐕)
wk-val-term (wk-cong π) (is-inr 𝐕) = is-inr (wk-val (Wk.wk-cong π) 𝐕)
wk-val-term (wk-cong π) is-param = is-param
wk-val-term (wk-cong π) (is-pair 𝐕 𝐖) = is-pair (wk-val (Wk.wk-cong π) 𝐕) (wk-val (Wk.wk-cong π) 𝐖)
wk-val-term (wk-cong π) (is-lam M) = is-lam (wk-comp (wk-cong (Wk.wk-cong π)) M)
wk-val-term (wk-wk π) is-unit = is-unit
wk-val-term (wk-wk π) (is-inl 𝐕) = is-inl (wk-val (Wk.wk-wk π) 𝐕)
wk-val-term (wk-wk π) (is-inr 𝐕) = is-inr (wk-val (Wk.wk-wk π) 𝐕)
wk-val-term (wk-wk π) is-param = is-param
wk-val-term (wk-wk π) (is-pair 𝐕 𝐖) = is-pair (wk-val (Wk.wk-wk π) 𝐕) (wk-val (Wk.wk-wk π) 𝐖)
wk-val-term (wk-wk π) (is-lam M) = is-lam (wk-comp (wk-cong (Wk.wk-wk π)) M)

lookup-term : MEnv Γ → Γ ∋ X → TermType X → Σ[ 𝐖 ∈ Val Γ X ] (ValTerm 𝐖)
lookup-term ⋄ () termtype
lookup-term (γ · unit) here termtype = unit , is-unit
lookup-term (γ · (param c)) here termtype = wk-val (wk-wk wk-id) (param c) , is-param
lookup-term (γ · (inl 𝐕)) here termtype = (inl (wk-val (wk-wk wk-id) 𝐕)) , is-inl (wk-val (wk-wk wk-id) 𝐕)
lookup-term (γ · (inr 𝐕)) here termtype = (inr (wk-val (wk-wk wk-id) 𝐕)) , is-inr (wk-val (wk-wk wk-id) 𝐕)
lookup-term (γ · pair 𝐕 𝐖) here termtype = wk-val (wk-wk wk-id) (pair 𝐕 𝐖) , is-pair (wk-val (wk-wk wk-id) 𝐕) (wk-val (wk-wk wk-id) 𝐖)
lookup-term (γ · lam M) here termtype = wk-val (wk-wk wk-id) (lam M) , is-lam (wk-comp (wk-cong (wk-wk wk-id)) M)
lookup-term (γ · var i) here termtype = let IH = lookup-term γ i termtype in wk-val (wk-wk wk-id) (proj₁ IH) , wk-val-term (wk-wk wk-id) (proj₂ IH)
lookup-term (γ · unit) (there i) termtype = let IH = lookup-term γ i termtype in wk-val (wk-wk wk-id) (proj₁ IH) , wk-val-term (wk-wk wk-id) (proj₂ IH)
lookup-term (γ · (inl V)) (there i) termtype = let IH = lookup-term γ i termtype in wk-val (wk-wk wk-id) (proj₁ IH) , wk-val-term (wk-wk wk-id) (proj₂ IH)
lookup-term (γ · (inr V)) (there i) termtype = let IH = lookup-term γ i termtype in wk-val (wk-wk wk-id) (proj₁ IH) , wk-val-term (wk-wk wk-id) (proj₂ IH)
lookup-term (γ · (param c)) (there i) termtype = let IH = lookup-term γ i termtype in wk-val (wk-wk wk-id) (proj₁ IH) , wk-val-term (wk-wk wk-id) (proj₂ IH)
lookup-term (γ · pair 𝐖 𝐖₁) (there i) termtype = let IH = lookup-term γ i termtype in wk-val (wk-wk wk-id) (proj₁ IH) , wk-val-term (wk-wk wk-id) (proj₂ IH)
lookup-term (γ · lam M) (there i) termtype = let IH = lookup-term γ i termtype in wk-val (wk-wk wk-id) (proj₁ IH) , wk-val-term (wk-wk wk-id) (proj₂ IH)
lookup-term (γ · var _) (there i) termtype = let IH = lookup-term γ i termtype in wk-val (wk-wk wk-id) (proj₁ IH) , wk-val-term (wk-wk wk-id) (proj₂ IH)
lookup-term (γ ·﹝ M ╎ p ╎ K ﹞) (there i) termtype = let IH = lookup-term γ i termtype in wk-val (wk-wk wk-id) (proj₁ IH) , wk-val-term (wk-wk wk-id) (proj₂ IH)

proj₁-val-term : Σ[ 𝐖 ∈ Val Γ (X `× Y) ] (ValTerm 𝐖) → Val Γ X
proj₁-val-term ((pair 𝐕 𝐖) , (is-pair 𝐕 𝐖)) = 𝐕
proj₁-val-term ((var i) , ())

proj₁-val : MEnv Γ → Val Γ (X `× Y) → Val Γ X
proj₁-val _ (pair 𝐕 𝐖) = 𝐕
proj₁-val ⋄ (var ())
proj₁-val (γ · 𝐖) (var here) = wk-val (wk-wk wk-id) (proj₁-val γ 𝐖)
proj₁-val (γ · _) (var (there i)) = wk-val (wk-wk wk-id) (proj₁-val γ (var i))
proj₁-val (γ ·﹝ _ ╎ _ ╎ _ ﹞) (var (there i)) = wk-val (wk-wk wk-id) (proj₁-val γ (var i))

proj₂-val-term : Σ[ 𝐖 ∈ Val Γ (X `× Y) ] (ValTerm 𝐖) → Val Γ Y
proj₂-val-term ((pair 𝐕 𝐖) , (is-pair 𝐕 𝐖)) = 𝐖
proj₂-val-term ((var i) , ())

proj₂-val : MEnv Γ → Val Γ (X `× Y) → Val Γ Y
proj₂-val _ (pair 𝐕 𝐖) = 𝐖
proj₂-val ⋄ (var ())
proj₂-val (γ · 𝐖) (var here) = wk-val (wk-wk wk-id) (proj₂-val γ 𝐖)
proj₂-val (γ · _) (var (there i)) = wk-val (wk-wk wk-id) (proj₂-val γ (var i))
proj₂-val (γ ·﹝ _ ╎ _ ╎ _ ﹞) (var (there i)) = wk-val (wk-wk wk-id) (proj₂-val γ (var i))

eval₁ : Γ ⊢ᵛ (X `× Y) → MEnv Γ → Val Γ X
eval₁ W γ = proj₁-val γ (eval γ W)

eval₂ : Γ ⊢ᵛ (X `× Y) → MEnv Γ → Val Γ Y
eval₂ W γ = proj₂-val γ (eval γ W)

lam-to-comp :  MEnv Γ → Val Γ (X `⇒ Y) → (Γ ∙ X) ⊢ᶜ Y
lam-to-comp γ (lam M) = M
lam-to-comp (γ · 𝐖) (var (there i)) = wk-comp (wk-cong (Wk.wk-wk wk-id)) (lam-to-comp γ (var i))
lam-to-comp (γ · lam M) (var here) = wk-comp (wk-cong (wk-wk wk-id)) M
lam-to-comp (γ · var i) (var here) = wk-comp (wk-cong (Wk.wk-wk wk-id)) (lam-to-comp γ (var i))
lam-to-comp (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)) = wk-comp (wk-cong (Wk.wk-wk wk-id)) (lam-to-comp γ (var i))

eval-app : MEnv Γ → Γ ⊢ᵛ (X `⇒ Y) → Γ ⊢ᵛ X
           → {π : Γ ⊇ Δ} → WkExt π → CStack Δ Y → CState
eval-app γ V W p K =
  let
    v = eval-gc γ p V
    w = eval-gc γ p W
    M = lam-to-comp (ψ-gc v) (result v)
    m = squash-env (split v) (split w)
    δ = proj₁ (gc γ (p-part₂ (mid-split m)))
    𝐖 = wk-val (π-part₂ (rhs-split m)) (result w)
  in
  ⟨ δ · 𝐖 ╎ wk-comp (wk-cong (π-part₂ (lhs-split m))) M ╎ wkext-wk (p-part₁ (mid-split m)) ╎ K ⟩

--------------------------------------------------------------------------

eval→-helper : (W : Γ ⊢ᵛ X) → (γ : MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → (K : CStack Δ X) → CState
eval→-helper W γ p K =
  let
    a = eval-gc γ p W
    𝐖 = result a
    δ = ψ-gc a
    r = p-part₁ (split a)
  in
  ⟨ δ ； 𝐖 ╎ r ╎ K ⟩

eval-case₀ : MEnv Γ → (V : Val Γ (X `+ Y)) → (ValTerm V) → (Γ ∙ X) ⊢ᶜ Z → (Γ ∙ Y) ⊢ᶜ Z → {π : Γ ⊇ Δ} → (p : WkExt π) → CStack Δ Z → CState
eval-case₀ γ (inl 𝐕) (is-inl 𝐕) M N p K = ⟨ γ · 𝐕 ╎ M ╎ wkext-wk p ╎ K ⟩
eval-case₀ γ (inr 𝐕) (is-inr 𝐕) M N p K = ⟨ γ · 𝐕 ╎ N ╎ wkext-wk p ╎ K ⟩

eval-sum : (γ : MEnv Γ) → (𝐕 : Val Γ (X `+ Y)) → Σ[ Δ ∈ Ctx ] Σ[ π ∈ Γ ⊇ Δ ] Σ[ p ∈ WkExt π ] Σ[ W ∈ Val Δ (X `+ Y) ] (ValTerm W)
eval-sum γ (inl 𝐕) = _ , wk-id , wkext-id , inl 𝐕 , is-inl 𝐕
eval-sum γ (inr 𝐕) = _ , wk-id , wkext-id , inr 𝐕 , is-inr 𝐕
eval-sum (γ · 𝐕) (var here) =
  let
    IH = eval-sum γ 𝐕
  in
  proj₁ IH , Wk.wk-wk (proj₁ (proj₂ IH)) , WkExt.wkext-wk (proj₁ (proj₂ (proj₂ IH))) , proj₁ (proj₂ (proj₂ (proj₂ IH))) , proj₂ (proj₂ (proj₂ (proj₂ IH)))
eval-sum (γ · 𝐕) (var (there i)) =
  let
    IH = eval-sum γ (var i)
  in
  proj₁ IH , Wk.wk-wk (proj₁ (proj₂ IH)) , WkExt.wkext-wk (proj₁ (proj₂ (proj₂ IH))) , proj₁ (proj₂ (proj₂ (proj₂ IH))) , proj₂ (proj₂ (proj₂ (proj₂ IH)))
eval-sum (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)) =
  let
    IH = eval-sum γ (var i)
  in
  proj₁ IH , Wk.wk-wk (proj₁ (proj₂ IH)) , WkExt.wkext-wk (proj₁ (proj₂ (proj₂ IH))) , proj₁ (proj₂ (proj₂ (proj₂ IH))) , proj₂ (proj₂ (proj₂ (proj₂ IH)))

eval-case : MEnv Γ → Γ ⊢ᵛ (X `+ Y) → (Γ ∙ X) ⊢ᶜ Z → (Γ ∙ Y) ⊢ᶜ Z → {π : Γ ⊇ Δ} → (p : WkExt π) → CStack Δ Z → CState
eval-case γ V M N p K =
  let
    e = eval-sum γ (eval γ V)
    π = proj₁ (proj₂ e)
    W = wk-val π (proj₁ (proj₂ (proj₂ (proj₂ e))))
    wt = wk-val-term π (proj₂ (proj₂ (proj₂ (proj₂ e))))
  in
  eval-case₀ γ W wt M N p K

data _→ᶜ_ : CState → CState → Set where

  eval→ :    {W : Γ ⊢ᵛ X} {γ : MEnv Γ} {π : Γ ⊇ Δ} {p : WkExt π} {K : CStack Δ X}
             -------------------------------------------
             →  ⟨ γ ╎ return W ╎ p ╎ K ⟩ →ᶜ eval→-helper W γ p K

  return→ :  {𝐖 : Val Γ X} {M : (Δ ∙ X) ⊢ᶜ Y} {γ : MEnv Γ} {Ψ : Ctx} {K : CStack Ψ Y}
             {π : Γ ⊇ Δ} {p : WkExt π} {π₁ : Δ ⊇ Ψ} {p₁ : WkExt π₁}
             --------------------------------------------------------------
             →  ⟨ γ ； 𝐖 ╎ p ╎ < M ； p₁ >∷ K ⟩ →ᶜ ⟨ γ · 𝐖 ╎ wk-comp (wk-cong π) M ╎ wkext-wk (wkext-trans p p₁) ╎ K ⟩

  push→ :    {M : Γ ⊢ᶜ X} {N : (Γ ∙ X) ⊢ᶜ Y} {γ : MEnv Γ} {π : Γ ⊇ Δ} {p : WkExt π} {K : CStack Δ Y}
             ----------------------------------------------------------------
             →  ⟨ γ ╎ push M N ╎ p ╎ K ⟩ →ᶜ ⟨ γ ╎ M ╎ wkext-id-π ╎ < N ； p >∷ K ⟩

  inc→ :     {M : (Γ ∙ `ℓ) ⊢ᶜ X} {N : (Γ ∙ `𝓅) ⊢ᶜ X} {γ : MEnv Γ} {π : Γ ⊇ Δ} {p : WkExt π} {K : CStack Δ X}
             ----------------------------------------------------------------
             →  ⟨ γ ╎ inc M N ╎ p ╎ K ⟩ →ᶜ ⟨ γ ·﹝ N ╎ p ╎ K ﹞ ╎ M ╎ wkext-wk p ╎ K ⟩

  rec→ :     {V : Γ ⊢ᵛ `ℓ} {W : Γ ⊢ᵛ `𝓅} {γ : MEnv Γ} {π : Γ ⊇ Δ} {p : WkExt π} {K : CStack Δ X}
             ------------------------------------------
             →  ⟨ γ ╎ rec V W ╎ p ╎ K ⟩ →ᶜ eval-jump V W γ

  pmᶜ→ :     {W : Γ ⊢ᵛ (X `× Y)} {γ : MEnv Γ}
             {M : (Γ ∙ X ∙ Y) ⊢ᶜ Z} {π : Γ ⊇ Δ} {p : WkExt π} {K : CStack Δ Z}
             -------------------------------------------------------------
             →  ⟨ γ ╎ pm W M ╎ p ╎ K ⟩ →ᶜ ⟨ γ · eval₁ W γ · wk-val (wk-wk wk-id) (eval₂ W γ) ╎ M ╎ wkext-wk (wkext-wk p) ╎ K ⟩

  case→ :    {V : Γ ⊢ᵛ (X `+ Y)} {γ : MEnv Γ}
             {M : (Γ ∙ X) ⊢ᶜ Z} {N : (Γ ∙ Y) ⊢ᶜ Z} {π : Γ ⊇ Δ} {p : WkExt π} {K : CStack Δ Z}
             -------------------------------------------------------------
             →  ⟨ γ ╎ case V M N ╎ p ╎ K ⟩ →ᶜ eval-case γ V M N p K

  app→ :     {V : Γ ⊢ᵛ (X `⇒ Y)} {W : Γ ⊢ᵛ X} {γ : MEnv Γ} {π : Γ ⊇ Δ} {p : WkExt π} {K : CStack Δ Y}
             ----------------------------------------------------------------
             →  ⟨ γ ╎ app V W ╎ p ╎ K ⟩ →ᶜ eval-app γ V W p K


determinismꟲ : {ℛ : Ty} {σ σ₁ : CState} (σ→σ₁₁ σ→σ₁₂ : σ →ᶜ σ₁) → (σ→σ₁₁ ≡ σ→σ₁₂)
determinismꟲ eval→ eval→ = refl
determinismꟲ return→ return→ = refl
determinismꟲ push→ push→ = refl
determinismꟲ inc→ inc→ = refl
determinismꟲ rec→ rec→ = refl
determinismꟲ pmᶜ→ pmᶜ→ = refl
determinismꟲ case→ case→ = refl
determinismꟲ app→ app→ = refl

open import Inception.Rewriting.Reduction _→ᶜ_

progress : (σ : CState) → Step? σ
progress ⟨ γ ； 𝐖 ╎ p ╎ ◻ ⟩ = done (λ ())
progress ⟨ γ ； 𝐖 ╎ p ╎ < x ； p₁ >∷ K ⟩ = next return→
progress ⟨ γ ╎ return V ╎ p ╎ K ⟩ = next eval→
progress ⟨ γ ╎ pm V M ╎ p ╎ K ⟩ = next pmᶜ→
progress ⟨ γ ╎ case V M N ╎ p ╎ K ⟩ = next case→
progress ⟨ γ ╎ push M N ╎ p ╎ K ⟩ = next push→
progress ⟨ γ ╎ app V W ╎ p ╎ K ⟩ = next app→
progress ⟨ γ ╎ rec V W ╎ p ╎ K ⟩ = next rec→
progress ⟨ γ ╎ inc M N ╎ p ╎ K ⟩ = next inc→


-- A Normal CState is a halting state and of the form ⟨ γ ； 𝐖 ╎ p ╎ ◻ ⟩.
halting-state :    (σ : CState) → Normal σ
                 → Σ[ Γ ∈ Ctx ] Σ[ π ∈ Γ ⊇ ε ] Σ[ p ∈ WkExt π ] Σ[ 𝐖 ∈ Val Γ ℛ ] Σ[ γ ∈ MEnv Γ ] σ ≡ ⟨ γ ； 𝐖 ╎ p ╎ ◻ ⟩
halting-state ⟨ γ ； 𝐖 ╎ p ╎ ◻ ⟩ normal = _ , _ , p , 𝐖 , γ , refl
halting-state ⟨ γ ； 𝐖 ╎ p ╎ < _ ； _ >∷ K ⟩ normal = ql (normal return→) _
halting-state ⟨ γ ╎ return _ ╎ p ╎ K ⟩ normal = ql (normal eval→) _
halting-state ⟨ γ ╎ pm _ _ ╎ p ╎ K ⟩ normal = ql (normal pmᶜ→) _
halting-state ⟨ γ ╎ case _ _ _ ╎ p ╎ K ⟩ normal = ql (normal case→) _
halting-state ⟨ γ ╎ push _ _ ╎ p ╎ K ⟩ normal = ql (normal push→) _
halting-state ⟨ γ ╎ app _ _ ╎ p ╎ K ⟩ normal = ql (normal app→) _
halting-state ⟨ γ ╎ rec _ _ ╎ p ╎ K ⟩ normal = ql (normal rec→) _
halting-state ⟨ γ ╎ inc _ _ ╎ p ╎ K ⟩ normal = ql (normal inc→) _
