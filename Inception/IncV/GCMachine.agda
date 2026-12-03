{-# OPTIONS --no-postfix-projections #-}

open import Inception.IncV.Data
import Inception.IncV.Syntax as Syntax using (Ty)
module Inception.IncV.GCMachine (𝒜 : Alg) (ℛ : Syntax.Ty 𝒜) where

open import Inception.IncV.Syntax 𝒜
open import Inception.Prelude

open import Data.Empty using (⊥)
open import Data.Product using (proj₁; proj₂; _,_; _×_; Σ-syntax)
open import Data.Unit using (⊤; tt)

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

  data OMVal : Ctx → Ty → Set where

    unit :
              -------------------
              OMVal Γ `𝟙

    pair :    (𝐕 : OMVal Γ X) → (𝐖 : OMVal Γ Y)
              -------------------------------------------------
              → OMVal Γ (X `× Y)

    lam :     (M : (Γ ∙ X) ⊢ᶜ Y)
              ----------------------------------------------------
              → OMVal Γ (X `⇒ Y)

    var :     (i : Γ ∋ X)
              ----------------------------------------------------
              → OMVal Γ X

    dat :     (N : 𝒟)
              ----------------------------------------------------
              → OMVal Γ `𝓅


  data MEnv : Ctx → Set where

    ⋄ :
               --------------
               MEnv ε

    _·_ :      MEnv Γ → OMVal Γ X
               ----------------------------------
               → MEnv (Γ ∙ X)

    _·﹝_╎_╎_﹞ :  MEnv Γ → (Γ ∙ `𝓅) ⊢ᶜ X → {π : Γ ⊇ Δ} → WkExt π → CStack Δ X
               ----------------------------------------------
               → MEnv (Γ ∙ `ℓ)

data CState : Set where

  ⟨_；_╎_╎_⟩ :  (γ : MEnv Γ) → (𝐖 : OMVal Γ X) → {π : Γ ⊇ Δ} → WkExt π → (K : CStack Δ X)
             -----------------------------------------------------------------
             → CState

  ⟨_╎_╎_╎_⟩ :  (γ : MEnv Γ) → (M : Γ ⊢ᶜ X) → {π : Γ ⊇ Δ} → WkExt π → (K : CStack Δ X)
             -----------------------------------------------------------------
             → CState


data TermType : Ty → Set where

  is-unit-type : TermType `𝟙

  is-pair-type : TermType (X `× Y)

  is-func-type : TermType (X `⇒ Y)

data OMValTerm : OMVal Γ X → Set where

  is-unit : OMValTerm {Γ = Γ} unit

  is-dat : {D : 𝒟} → OMValTerm {Γ = Γ} (dat D)

  is-pair : (𝐕 : OMVal Γ X) → (𝐖 : OMVal Γ Y) → OMValTerm (pair 𝐕 𝐖)

  is-lam  : (M : (Γ ∙ X) ⊢ᶜ Y) → OMValTerm (lam M)

wk-omval : Γ ⊇ Δ → OMVal Δ X → OMVal Γ X
wk-omval π unit = unit
wk-omval π (pair 𝐕 𝐖) = pair (wk-omval π 𝐕) (wk-omval π 𝐖)
wk-omval π (lam M) = lam (wk-comp (wk-cong π) M)
wk-omval π (var i) = var (wk-mem π i)
wk-omval π (dat D) = dat D

data MEnvExt : (π : Γ ⊇ Δ) → (γ : MEnv Γ) → (δ : MEnv Δ) → Set where

  --menv-id : (π : Γ ⊇ Γ) → (γ : MEnv Γ) → MEnvExt π γ γ
  menv-id : (γ : MEnv Γ) → MEnvExt wk-id γ γ

  menv-wk-omval : {π : Γ ⊇ Δ} → {γ : MEnv Γ} → {δ : MEnv Δ} → MEnvExt π γ δ → (𝐖 : OMVal Γ X)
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

--------------------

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

--------------------

{-
gc : MEnv Γ → {π : Γ ⊇ Δ} → WkExt π → MEnv Δ
gc ⋄ wkext-id = ⋄
gc (γ · 𝐖) wkext-id = γ · 𝐖
gc (γ · _) (wkext-wk p) = gc γ p
gc (γ ·﹝ M ╎ p ╎ K ﹞) wkext-id = γ ·﹝ M ╎ p ╎ K ﹞
gc (γ ·﹝ M ╎ p ╎ K ﹞) (wkext-wk p₁) = gc γ p₁
-}

gc : (γ : MEnv Γ) → {π : Γ ⊇ Δ} → WkExt π → Σ[ δ ∈ MEnv Δ ] (MEnvExt π γ δ)
gc ⋄ wkext-id = ⋄ , menv-id ⋄
gc (γ · 𝐖) wkext-id = γ · 𝐖 , menv-id (γ · 𝐖)
gc (γ · _) (wkext-wk p) = let IH = gc γ p in proj₁ IH , menv-wk-omval (proj₂ IH) _
gc (γ ·﹝ M ╎ p ╎ K ﹞) wkext-id = γ ·﹝ M ╎ p ╎ K ﹞ , menv-id (γ ·﹝ M ╎ p ╎ K ﹞)
gc (γ ·﹝ M ╎ p ╎ K ﹞) (wkext-wk p₁) = let IH = gc γ p₁ in proj₁ IH , menv-wk-jump (proj₂ IH) M p K

lookup : Γ ∋ X → MEnv Γ → OMVal Γ X
lookup here (γ · 𝐖) = wk-omval (wk-wk wk-id) 𝐖
lookup here (γ ·﹝ 𝐖 ╎ π ╎ K ﹞) = var here
lookup (there x) (γ · 𝐖) = wk-omval (wk-wk wk-id) (lookup x γ)
lookup (there x) (γ ·﹝ 𝐖 ╎ π ╎ K ﹞) = wk-omval (wk-wk wk-id) (lookup x γ)

gc-menvext : (γ : MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → MEnvExt π γ (proj₁ (gc γ p))
--gc-menvext ⋄ {π = wk-ε} wkext-id = menv-id Wk.wk-ε ⋄
gc-menvext ⋄ {π = wk-ε} wkext-id = menv-id ⋄
--gc-menvext (γ · x) {π = wk-cong π} wkext-id = menv-id (Wk.wk-cong π) (γ · x)
gc-menvext (γ · x) {π = wk-cong π} wkext-id = menv-id (γ · x)
--gc-menvext (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) {π = wk-cong π} wkext-id = menv-id (Wk.wk-cong π) (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞)
gc-menvext (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) {π = wk-cong π} wkext-id = menv-id (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞)
--gc-menvext (γ · x) {π = wk-wk π} wkext-id = menv-id (Wk.wk-wk π) (γ · x)
--gc-menvext (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) {π = wk-wk π} wkext-id = menv-id (Wk.wk-wk π) (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞)
gc-menvext (γ · x) {π = wk-wk π} (wkext-wk p) = menv-wk-omval (gc-menvext γ p) x
gc-menvext (γ ·﹝ M ╎ r ╎ K ﹞) {π = wk-wk π} (wkext-wk p) = menv-wk-jump (gc-menvext γ p) M r K

record EvalGC {Γ Δ : Ctx} (γ : MEnv Γ) {π : Γ ⊇ Δ} (p : WkExt π) (X : Ty) : Set where
  field
    Ψ-gc : Ctx
    ψ-gc : MEnv Ψ-gc
    split : MEnvExtSplit γ ψ-gc (proj₁ (gc γ p))
    menvext : MEnvExt (π-part₂ split) γ ψ-gc -- TODO: remove (included in above)
    result : OMVal Ψ-gc X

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
           --menvext = menv-wk-omval (menv-id wk-id γ) (pair 𝐕 𝐖) ;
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
           --menvext = menv-wk-omval (menv-id wk-id γ) (lam M) ;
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
lookup-gc (γ · (dat D)) {π = wk-wk π} (wkext-wk wx) here =
  record { ψ-gc = γ ;
           split = record { π-part₁ = π ;
                            π-part₂ = wk-wk wk-id ;
                            p-part₁ = wx ;
                            p-part₂ = wkext-wk wkext-id ;
                            m-part₁ = gc-menvext γ wx ;
                            m-part₂ = menv-wk-omval (menv-id γ) (dat D) } ;
           --menvext = menv-wk-omval (menv-id wk-id γ) (dat D) ;
           menvext = menv-wk-omval (menv-id γ) (dat D) ;
           result = dat D }
lookup-gc (γ · (dat D)) {π = wk-wk π} (wkext-wk wx) (there i) =
  let
    IH = lookup-gc γ wx i
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-omval (m-part₂ (split IH)) (dat D) } ;
           menvext = menv-wk-omval (menvext IH) (dat D) ;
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
           --menvext = menv-id wk-id (γ ·﹝ M ╎ wx ╎ K ﹞) ;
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

eval : MEnv Γ → Γ ⊢ᵛ X → OMVal Γ X
eval γ (var i) = lookup i γ
eval γ (lam M) = lam M
eval γ (pair V W) = pair (eval γ V) (eval γ W)
eval γ unit = unit
eval γ (dat D) = dat D
eval γ (op o a) = dat (apply o a)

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
           --menvext = menv-id wk-id γ ;
           menvext = menv-id γ ;
           result = lam M }
eval-gc γ wx (pair V W) =
  let
    IH₁ = eval-gc γ wx V
    IH₂ = eval-gc γ wx W
    --m = squash (split IH₁) (split IH₂)
    m = squash-env (split IH₁) (split IH₂)
    s = mid-split m
  in
  record { ψ-gc = ψ-merge m ; --proj₁ (gc γ (p-part₂ (mid-split m))) ;
           split = mid-split m;
           menvext = m-part₂ (mid-split m) ; --gc-menvext γ (p-part₂ (mid-split m)) ;
           result = pair (wk-omval (π-part₂ (lhs-split m)) (result IH₁)) (wk-omval (π-part₂ (rhs-split m)) (result IH₂)) }
eval-gc {Δ = Δ} γ wkext-id unit =
  record { ψ-gc = γ ;
           split = record { π-part₁ = wk-id ;
                            π-part₂ = wk-id ;
                            p-part₁ = wkext-id ;
                            p-part₂ = wkext-id ;
                            m-part₁ = gc-menvext γ WkExt.wkext-id ;
                            m-part₂ = menv-id γ } ;
           --menvext = menv-id wk-id γ ;
           menvext = menv-id γ ;
           result = unit }
eval-gc {Δ = Δ} γ wkext-id (dat D) =
  record { ψ-gc = γ ;
           split = record { π-part₁ = wk-id ;
                            π-part₂ = wk-id ;
                            p-part₁ = wkext-id ;
                            p-part₂ = wkext-id ;
                            m-part₁ = gc-menvext γ WkExt.wkext-id ;
                            m-part₂ = menv-id γ } ;
           --menvext = menv-id wk-id γ ;
           menvext = menv-id γ ;
           result = dat D }
eval-gc {Δ = Δ} γ wkext-id (op o a) =
  record { ψ-gc = γ ;
           split = record { π-part₁ = wk-id ;
                            π-part₂ = wk-id ;
                            p-part₁ = wkext-id ;
                            p-part₂ = wkext-id ;
                            m-part₁ = gc-menvext γ WkExt.wkext-id ;
                            m-part₂ = menv-id γ } ;
           --menvext = menv-id wk-id γ ;
           menvext = menv-id γ ;
           result = dat (apply o a) }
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
eval-gc {Δ = Δ} (γ · 𝐖) (wkext-wk wx) (dat D) =
  let
    IH = eval-gc γ wx (dat D)
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-omval (m-part₂ (split IH)) 𝐖 } ;
           menvext = menv-wk-omval (menvext IH) 𝐖 ;
           result = dat D }
eval-gc {Δ = Δ} (γ · 𝐖) (wkext-wk wx) (op o a) =
  let
    IH = eval-gc γ wx (op o a)
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-omval (m-part₂ (split IH)) 𝐖 } ;
           menvext = menv-wk-omval (menvext IH) 𝐖 ;
           result = dat (apply o a) }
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
eval-gc {Δ = Δ} (γ ·﹝ M ╎ p ╎ K ﹞) (wkext-wk wx) (dat D) =
  let
    IH = eval-gc γ wx (dat D)
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-jump (m-part₂ (split IH)) M p K } ;
           menvext = menv-wk-jump (menvext IH) M p K ;
           result = dat D }
eval-gc {Δ = Δ} (γ ·﹝ M ╎ p ╎ K ﹞) (wkext-wk wx) (op o a) =
  let
    IH = eval-gc γ wx (op o a)
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) ;
                            m-part₁ = m-part₁ (split IH) ;
                            m-part₂ = menv-wk-jump (m-part₂ (split IH)) M p K } ;
           menvext = menv-wk-jump (menvext IH) M p K ;
           result = dat (apply o a) }

{- AAA
record EvalGC {Γ Δ : Ctx} (γ : MEnv Γ) {π : Γ ⊇ Δ} (p : WkExt π) (X : Ty) : Set where
  field
    Ψ-gc : Ctx
    ψ-gc : MEnv Ψ-gc
    split : WkExtSplit Γ Ψ-gc Δ
    menvext : MEnvExt (π-part₂ split) γ ψ-gc
    result : OMVal Ψ-gc X

open EvalGC


--

lookup-gc : (γ : MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → Γ ∋ X → EvalGC γ p X

lookup-gc {Γ = Γ} γ wkext-id i =
  record { Ψ-gc = Γ ;
           ψ-gc = γ ;
           split = record { π-part₁ = wk-id ;
                            π-part₂ = wk-id ;
                            p-part₁ = wkext-id ;
                            p-part₂ = wkext-id } ;
           menvext = menv-id γ ;
           result = lookup i γ }

lookup-gc {Δ = Δ} (γ · unit) {π = wk-wk π} (wkext-wk wx) here =
  record { ψ-gc = proj₁ (gc γ wx) ;
           split = record { π-part₁ = wk-id ;
                            π-part₂ = wk-wk π ;
                            p-part₁ = wkext-id ;
                            p-part₂ = wkext-wk wx } ;
           menvext = menv-wk-omval (gc-menvext γ wx) unit ;
           result = unit }
lookup-gc (γ · pair 𝐕 𝐖) {π = wk-wk π} (wkext-wk wx) here =
  record { ψ-gc = γ ;
           split = record { π-part₁ = π ;
                            π-part₂ = wk-wk wk-id ;
                            p-part₁ = wx ;
                            p-part₂ = wkext-wk wkext-id } ;
           --menvext = menv-wk-omval (menv-id wk-id γ) (pair 𝐕 𝐖) ;
           menvext = menv-wk-omval (menv-id γ) (pair 𝐕 𝐖) ;
           result = pair 𝐕 𝐖 }
lookup-gc (γ · lam M) {π = wk-wk π} (wkext-wk wx) here =
  record { ψ-gc = γ ;
           split = record { π-part₁ = π ;
                            π-part₂ = wk-wk wk-id ;
                            p-part₁ = wx ;
                            p-part₂ = wkext-wk wkext-id } ;
           --menvext = menv-wk-omval (menv-id wk-id γ) (lam M) ;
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
                            p-part₂ = wkext-wk (p-part₂ (split IH))} ;
           menvext = menv-wk-omval (menvext IH) (var i) ;
           result = result IH }
lookup-gc (γ · (dat D)) {π = wk-wk π} (wkext-wk wx) here =
  record { ψ-gc = γ ;
           split = record { π-part₁ = π ;
                            π-part₂ = wk-wk wk-id ;
                            p-part₁ = wx ;
                            p-part₂ = wkext-wk wkext-id } ;
           --menvext = menv-wk-omval (menv-id wk-id γ) (dat D) ;
           menvext = menv-wk-omval (menv-id γ) (dat D) ;
           result = dat D }
lookup-gc (γ · (dat D)) {π = wk-wk π} (wkext-wk wx) (there i) =
  let
    IH = lookup-gc γ wx i
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH))} ;
           menvext = menv-wk-omval (menvext IH) (dat D) ;
           result = result IH }
lookup-gc (γ · unit) {π = wk-wk π} (wkext-wk wx) (there i) =
  let
    IH = lookup-gc γ wx i
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH))} ;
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
                            p-part₂ = wkext-wk (p-part₂ (split IH))} ;
           menvext = menv-wk-omval (menvext IH) (pair 𝐕 𝐖) ;
           result = result IH }
lookup-gc (γ · lam M) {π = wk-wk π} (wkext-wk wx) (there i) =
  let
    IH = lookup-gc γ wx i
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) } ;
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
                            p-part₂ = wkext-wk (p-part₂ (split IH)) } ;
           menvext = menv-wk-omval (menvext IH) (var i₂) ;
           result = result IH }
lookup-gc (γ ·﹝ M ╎ wx ╎ K ﹞) {π = π} (wkext-wk wx₁) here =
  record { ψ-gc = γ ·﹝ M ╎ wx ╎ K ﹞ ;
           split = record { π-part₂ = wk-id ;
                            p-part₁ = wkext-wk wx₁ ;
                            p-part₂ = wkext-id } ;
           --menvext = menv-id wk-id (γ ·﹝ M ╎ wx ╎ K ﹞) ;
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
                            p-part₂ = wkext-wk (p-part₂ (split IH))} ;
           menvext = menv-wk-jump (menvext IH) M wx K ;
           result = result IH }

--

eval : MEnv Γ → Γ ⊢ᵛ X → OMVal Γ X
eval γ (var i) = lookup i γ
eval γ (lam M) = lam M
eval γ (pair V W) = pair (eval γ V) (eval γ W)
eval γ unit = unit
eval γ (dat D) = dat D
eval γ (op o a) = dat (apply o a)

eval-gc : (γ : MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → Γ ⊢ᵛ X → EvalGC γ p X
eval-gc γ wx (var i) = lookup-gc γ wx i
eval-gc γ {π = π} wx (lam M) =
  record { ψ-gc = γ ;
           split = record { π-part₁ = π ;
                            π-part₂ = wk-id ;
                            p-part₁ = wx ;
                            p-part₂ = wkext-id } ;
           --menvext = menv-id wk-id γ ;
           menvext = menv-id γ ;
           result = lam M }
eval-gc γ wx (pair V W) =
  let
    IH₁ = eval-gc γ wx V
    IH₂ = eval-gc γ wx W
    m = squash (split IH₁) (split IH₂)
  in
  record { ψ-gc = proj₁ (gc γ (p-part₂ (mid-split m))) ;
           split = mid-split m;
           menvext = gc-menvext γ (p-part₂ (mid-split m)) ;
           result = pair (wk-omval (π-part₂ (lhs-split m)) (result IH₁)) (wk-omval (π-part₂ (rhs-split m)) (result IH₂)) }
eval-gc {Δ = Δ} γ wkext-id unit =
  record { ψ-gc = γ ;
           split = record { π-part₁ = wk-id ;
                            π-part₂ = wk-id ;
                            p-part₁ = wkext-id ;
                            p-part₂ = wkext-id } ;
           --menvext = menv-id wk-id γ ;
           menvext = menv-id γ ;
           result = unit }
eval-gc {Δ = Δ} γ wkext-id (dat D) =
  record { ψ-gc = γ ;
           split = record { π-part₁ = wk-id ;
                            π-part₂ = wk-id ;
                            p-part₁ = wkext-id ;
                            p-part₂ = wkext-id } ;
           --menvext = menv-id wk-id γ ;
           menvext = menv-id γ ;
           result = dat D }
eval-gc {Δ = Δ} γ wkext-id (op o a) =
  record { ψ-gc = γ ;
           split = record { π-part₁ = wk-id ;
                            π-part₂ = wk-id ;
                            p-part₁ = wkext-id ;
                            p-part₂ = wkext-id } ;
           --menvext = menv-id wk-id γ ;
           menvext = menv-id γ ;
           result = dat (apply o a) }
eval-gc {Δ = Δ} (γ · 𝐖) (wkext-wk wx) unit =
  let
    IH = eval-gc γ wx unit
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) } ;
           menvext = menv-wk-omval (menvext IH) 𝐖 ;
           result = unit }
eval-gc {Δ = Δ} (γ · 𝐖) (wkext-wk wx) (dat D) =
  let
    IH = eval-gc γ wx (dat D)
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) } ;
           menvext = menv-wk-omval (menvext IH) 𝐖 ;
           result = dat D }
eval-gc {Δ = Δ} (γ · 𝐖) (wkext-wk wx) (op o a) =
  let
    IH = eval-gc γ wx (op o a)
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH)) } ;
           menvext = menv-wk-omval (menvext IH) 𝐖 ;
           result = dat (apply o a) }
eval-gc {Δ = Δ} (γ ·﹝ M ╎ p ╎ K ﹞) (wkext-wk wx) unit =
  let
    IH = eval-gc γ wx unit
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH))} ;
           menvext = menv-wk-jump (menvext IH) M p K ;
           result = unit }
eval-gc {Δ = Δ} (γ ·﹝ M ╎ p ╎ K ﹞) (wkext-wk wx) (dat D) =
  let
    IH = eval-gc γ wx (dat D)
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH))} ;
           menvext = menv-wk-jump (menvext IH) M p K ;
           result = dat D }
eval-gc {Δ = Δ} (γ ·﹝ M ╎ p ╎ K ﹞) (wkext-wk wx) (op o a) =
  let
    IH = eval-gc γ wx (op o a)
  in
  record { ψ-gc = ψ-gc IH ;
           split = record { π-part₁ = π-part₁ (split IH) ;
                            π-part₂ = wk-wk (π-part₂ (split IH)) ;
                            p-part₁ = p-part₁ (split IH) ;
                            p-part₂ = wkext-wk (p-part₂ (split IH))} ;
           menvext = menv-wk-jump (menvext IH) M p K ;
           result = dat (apply o a) }

AAA -}
--------------------------------------------------------------------------

str-dat : OMVal Γ `𝓅 → {π : Γ ⊇ Δ} → (WkExt π) → (MEnv Γ) → OMVal Δ `𝓅
str-dat (var here) wkext-id γ = var here
str-dat (var here) (wkext-wk p) (γ · 𝐖) = str-dat 𝐖 p γ
str-dat (var (there i)) wkext-id (γ · 𝐖) = var (there i)
str-dat (var (there i)) wkext-id (γ ·﹝ M ╎ p ╎ K ﹞) = var (there i)
str-dat (var (there i)) (wkext-wk p) (γ · 𝐖) = str-dat (var i) p γ
str-dat (var (there i)) (wkext-wk p) (γ ·﹝ M ╎ p₁ ╎ K ﹞) = str-dat (var i) p γ
str-dat (dat N) p γ = dat N

lookup-label : Γ ∋ `ℓ → OMVal Γ `𝓅 → MEnv Γ → CState
lookup-label here V (γ · var i) = lookup-label i (str-dat V (wkext-wk {π = wk-id} wkext-id) (γ · var i)) γ
lookup-label here V (γ ·﹝ M ╎ p ╎ K ﹞) = ⟨ γ · str-dat V (wkext-wk {π = wk-id} wkext-id) (γ ·﹝ M ╎ p ╎ K ﹞) ╎ M ╎ wkext-wk p ╎ K ⟩
lookup-label (there i) V (γ · 𝐖) = lookup-label i (str-dat V (wkext-wk {π = wk-id} wkext-id) (γ · 𝐖)) γ
lookup-label (there i) V (γ ·﹝ M ╎ p ╎ K ﹞) = lookup-label i (str-dat V (wkext-wk {π = wk-id} wkext-id) (γ · var i)) γ

eval-jump : Γ ⊢ᵛ `ℓ → Γ ⊢ᵛ `𝓅 → MEnv Γ → CState
eval-jump (var i) V γ = lookup-label i (eval γ V) γ

--------------------------------------------------------------------------

wk-omval-term : (π : Γ ⊇ Δ) → {𝐖 : OMVal Δ X} → (OMValTerm 𝐖) → (OMValTerm (wk-omval π 𝐖))
wk-omval-term wk-ε is-unit = is-unit
wk-omval-term wk-ε is-dat = is-dat
wk-omval-term wk-ε (is-pair 𝐕 𝐖) = is-pair (wk-omval Wk.wk-ε 𝐕) (wk-omval Wk.wk-ε 𝐖)
wk-omval-term wk-ε (is-lam M) = is-lam (wk-comp (wk-cong Wk.wk-ε) M)
wk-omval-term (wk-cong π) is-unit = is-unit
wk-omval-term (wk-cong π) is-dat = is-dat
wk-omval-term (wk-cong π) (is-pair 𝐕 𝐖) = is-pair (wk-omval (Wk.wk-cong π) 𝐕) (wk-omval (Wk.wk-cong π) 𝐖)
wk-omval-term (wk-cong π) (is-lam M) = is-lam (wk-comp (wk-cong (Wk.wk-cong π)) M)
wk-omval-term (wk-wk π) is-unit = is-unit
wk-omval-term (wk-wk π) is-dat = is-dat
wk-omval-term (wk-wk π) (is-pair 𝐕 𝐖) = is-pair (wk-omval (Wk.wk-wk π) 𝐕) (wk-omval (Wk.wk-wk π) 𝐖)
wk-omval-term (wk-wk π) (is-lam M) = is-lam (wk-comp (wk-cong (Wk.wk-wk π)) M)

lookup-term : MEnv Γ → Γ ∋ X → TermType X → Σ[ 𝐖 ∈ OMVal Γ X ] (OMValTerm 𝐖)
lookup-term ⋄ () termtype
lookup-term (γ · unit) here termtype = unit , is-unit
lookup-term (γ · (dat D)) here termtype = (dat D) , is-dat
lookup-term (γ · pair 𝐕 𝐖) here termtype = wk-omval (wk-wk wk-id) (pair 𝐕 𝐖) , is-pair (wk-omval (wk-wk wk-id) 𝐕) (wk-omval (wk-wk wk-id) 𝐖)
lookup-term (γ · lam M) here termtype = wk-omval (wk-wk wk-id) (lam M) , is-lam (wk-comp (wk-cong (wk-wk wk-id)) M)
lookup-term (γ · var i) here termtype = let IH = lookup-term γ i termtype in wk-omval (wk-wk wk-id) (proj₁ IH) , wk-omval-term (wk-wk wk-id) (proj₂ IH)
lookup-term (γ · unit) (there i) termtype = let IH = lookup-term γ i termtype in wk-omval (wk-wk wk-id) (proj₁ IH) , wk-omval-term (wk-wk wk-id) (proj₂ IH)
lookup-term (γ · (dat D)) (there i) termtype = let IH = lookup-term γ i termtype in wk-omval (wk-wk wk-id) (proj₁ IH) , wk-omval-term (wk-wk wk-id) (proj₂ IH)
lookup-term (γ · pair 𝐖 𝐖₁) (there i) termtype = let IH = lookup-term γ i termtype in wk-omval (wk-wk wk-id) (proj₁ IH) , wk-omval-term (wk-wk wk-id) (proj₂ IH)
lookup-term (γ · lam M) (there i) termtype = let IH = lookup-term γ i termtype in wk-omval (wk-wk wk-id) (proj₁ IH) , wk-omval-term (wk-wk wk-id) (proj₂ IH)
lookup-term (γ · var _) (there i) termtype = let IH = lookup-term γ i termtype in wk-omval (wk-wk wk-id) (proj₁ IH) , wk-omval-term (wk-wk wk-id) (proj₂ IH)
lookup-term (γ ·﹝ M ╎ p ╎ K ﹞) (there i) termtype = let IH = lookup-term γ i termtype in wk-omval (wk-wk wk-id) (proj₁ IH) , wk-omval-term (wk-wk wk-id) (proj₂ IH)

proj₁-omval-term : Σ[ 𝐖 ∈ OMVal Γ (X `× Y) ] (OMValTerm 𝐖) → OMVal Γ X
proj₁-omval-term ((pair 𝐕 𝐖) , (is-pair 𝐕 𝐖)) = 𝐕
proj₁-omval-term ((var i) , ())

proj₁-omval : MEnv Γ → OMVal Γ (X `× Y) → OMVal Γ X
proj₁-omval _ (pair 𝐕 𝐖) = 𝐕
proj₁-omval ⋄ (var ())
--proj₁-omval (γ · 𝐖) (var here) = proj₁-omval-term (lookup-term (γ · 𝐖) here is-pair-type)
proj₁-omval (γ · 𝐖) (var here) = wk-omval (wk-wk wk-id) (proj₁-omval γ 𝐖)--proj₁-omval-term (lookup-term (γ · 𝐖) here is-pair-type)
proj₁-omval (γ · _) (var (there i)) = wk-omval (wk-wk wk-id) (proj₁-omval γ (var i))
proj₁-omval (γ ·﹝ _ ╎ _ ╎ _ ﹞) (var (there i)) = wk-omval (wk-wk wk-id) (proj₁-omval γ (var i))

proj₂-omval-term : Σ[ 𝐖 ∈ OMVal Γ (X `× Y) ] (OMValTerm 𝐖) → OMVal Γ Y
proj₂-omval-term ((pair 𝐕 𝐖) , (is-pair 𝐕 𝐖)) = 𝐖
proj₂-omval-term ((var i) , ())

proj₂-omval : MEnv Γ → OMVal Γ (X `× Y) → OMVal Γ Y
proj₂-omval _ (pair 𝐕 𝐖) = 𝐖
proj₂-omval ⋄ (var ())
--proj₂-omval (γ · 𝐖) (var here) = proj₂-omval-term (lookup-term (γ · 𝐖) here is-pair-type)
proj₂-omval (γ · 𝐖) (var here) = wk-omval (wk-wk wk-id) (proj₂-omval γ 𝐖)
proj₂-omval (γ · _) (var (there i)) = wk-omval (wk-wk wk-id) (proj₂-omval γ (var i))
proj₂-omval (γ ·﹝ _ ╎ _ ╎ _ ﹞) (var (there i)) = wk-omval (wk-wk wk-id) (proj₂-omval γ (var i))

eval₁ : Γ ⊢ᵛ (X `× Y) → MEnv Γ → OMVal Γ X
eval₁ W γ = proj₁-omval γ (eval γ W)

eval₂ : Γ ⊢ᵛ (X `× Y) → MEnv Γ → OMVal Γ Y
eval₂ W γ = proj₂-omval γ (eval γ W)

{-
lam-term-to-comp : Σ[ 𝐖 ∈ OMVal Γ (X `⇒ Y) ] (OMValTerm 𝐖) → (Γ ∙ X) ⊢ᶜ Y
lam-term-to-comp ((lam M) , (is-lam M)) = M
lam-term-to-comp ((var i) , ())

lam-to-comp :  MEnv Γ → OMVal Γ (X `⇒ Y) → (Γ ∙ X) ⊢ᶜ Y
lam-to-comp γ (lam M) = M
lam-to-comp γ (var i) = lam-term-to-comp (lookup-term γ i is-func-type)
-}

lam-to-comp :  MEnv Γ → OMVal Γ (X `⇒ Y) → (Γ ∙ X) ⊢ᶜ Y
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
    --m = squash (split v) (split w)
    m = squash-env (split v) (split w)
    δ = proj₁ (gc γ (p-part₂ (mid-split m)))
    𝐖 = wk-omval (π-part₂ (rhs-split m)) (result w)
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

data _→ᶜ_ : CState → CState → Set where

  eval→ :    {W : Γ ⊢ᵛ X} {γ : MEnv Γ} {π : Γ ⊇ Δ} {p : WkExt π} {K : CStack Δ X}
             -------------------------------------------
             →  ⟨ γ ╎ return W ╎ p ╎ K ⟩ →ᶜ eval→-helper W γ p K

  return→ :  {𝐖 : OMVal Γ X} {M : (Δ ∙ X) ⊢ᶜ Y} {γ : MEnv Γ} {Ψ : Ctx} {K : CStack Ψ Y}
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
             →  ⟨ γ ╎ pm W M ╎ p ╎ K ⟩ →ᶜ ⟨ γ · eval₁ W γ · wk-omval (wk-wk wk-id) (eval₂ W γ) ╎ M ╎ wkext-wk (wkext-wk p) ╎ K ⟩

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
determinismꟲ app→ app→ = refl

open import Inception.Rewriting.Reduction _→ᶜ_

progress : (σ : CState) → Step? σ
progress ⟨ γ ； 𝐖 ╎ p ╎ ◻ ⟩ = done (λ ())
progress ⟨ γ ； 𝐖 ╎ p ╎ < x ； p₁ >∷ K ⟩ = next return→
progress ⟨ γ ╎ return V ╎ p ╎ K ⟩ = next eval→
progress ⟨ γ ╎ pm V M ╎ p ╎ K ⟩ = next pmᶜ→
progress ⟨ γ ╎ push M N ╎ p ╎ K ⟩ = next push→
progress ⟨ γ ╎ app V W ╎ p ╎ K ⟩ = next app→
progress ⟨ γ ╎ rec V W ╎ p ╎ K ⟩ = next rec→
progress ⟨ γ ╎ inc M N ╎ p ╎ K ⟩ = next inc→


-- A Normal CState is a halting state and of the form ⟨ γ ； 𝐖 ╎ p ╎ ◻ ⟩.
halting-state :    (σ : CState) → Normal σ
                 → Σ[ Γ ∈ Ctx ] Σ[ π ∈ Γ ⊇ ε ] Σ[ p ∈ WkExt π ] Σ[ 𝐖 ∈ OMVal Γ ℛ ] Σ[ γ ∈ MEnv Γ ] σ ≡ ⟨ γ ； 𝐖 ╎ p ╎ ◻ ⟩
halting-state ⟨ γ ； 𝐖 ╎ p ╎ ◻ ⟩ normal = _ , _ , p , 𝐖 , γ , refl
halting-state ⟨ γ ； 𝐖 ╎ p ╎ < _ ； _ >∷ K ⟩ normal = ql (normal return→) _
halting-state ⟨ γ ╎ return _ ╎ p ╎ K ⟩ normal = ql (normal eval→) _
halting-state ⟨ γ ╎ pm _ _ ╎ p ╎ K ⟩ normal = ql (normal pmᶜ→) _
halting-state ⟨ γ ╎ push _ _ ╎ p ╎ K ⟩ normal = ql (normal push→) _
halting-state ⟨ γ ╎ app _ _ ╎ p ╎ K ⟩ normal = ql (normal app→) _
halting-state ⟨ γ ╎ rec _ _ ╎ p ╎ K ⟩ normal = ql (normal rec→) _
halting-state ⟨ γ ╎ inc _ _ ╎ p ╎ K ⟩ normal = ql (normal inc→) _

