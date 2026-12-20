open import Inception.Param.Theory using (Theory; Model)

module Inception.Translation.IncSum.LamLamBar (𝕋 : Theory) where

open import Data.Vec using (Vec; []; _∷_)
import Inception.IncSum.Semantics
import Inception.IncSum.Syntax 𝕋 as I
import Inception.LamLamBar.CPS
open import Inception.LamLamBar.Syntax 𝕋
import Inception.Param.Map
import Inception.Param.Sem
open import Inception.Prelude

--------------------------------------------------------------------------
-- types and contexts

⟦_⟧ : I.Ty → Ty
⟦ I.`𝟙 ⟧     = `𝟙
⟦ X I.`× Y ⟧ = ⟦ X ⟧ `× ⟦ Y ⟧
⟦ X I.`+ Y ⟧ = ⟦ X ⟧ `+ ⟦ Y ⟧
⟦ X I.`⇒ Y ⟧ = ⟦ X ⟧ `⇒ ⟦ Y ⟧
⟦ I.`ℓ ⟧     = `𝓅 ̃
⟦ I.`𝓅 ⟧     = `𝓅

open import Inception.Ctx.Map ⟦_⟧ public
open Inception.Param.Map ⟦_⟧ I.`𝓅 𝕋 public using (tr-p; tr-ps)

--------------------------------------------------------------------------
-- values and computations

mutual
  ⟦_⟧ᵛ : I.Γ I.⊢ᵛ I.X → ⟦ I.Γ ⟧ˣ ⊢ᵛ ⟦ I.X ⟧
  ⟦ I.var i ⟧ᵛ    = var ⟦ i ⟧ⁱ
  ⟦ I.lam M ⟧ᵛ    = lam ⟦ M ⟧ᶜ
  ⟦ I.pair V W ⟧ᵛ = pair ⟦ V ⟧ᵛ ⟦ W ⟧ᵛ
  ⟦ I.inl V ⟧ᵛ    = inl ⟦ V ⟧ᵛ
  ⟦ I.inr V ⟧ᵛ    = inr ⟦ V ⟧ᵛ
  ⟦ I.unit ⟧ᵛ     = unit
  ⟦ I.param t ⟧ᵛ  = param (tr-p t)

  ⟦_⟧ᶜ : I.Γ I.⊢ᶜ I.X → ⟦ I.Γ ⟧ˣ ⊢ᶜ ⟦ I.X ⟧
  ⟦ I.return V ⟧ᶜ   = return ⟦ V ⟧ᵛ
  ⟦ I.pm V M ⟧ᶜ     = pm ⟦ V ⟧ᵛ ⟦ M ⟧ᶜ
  ⟦ I.case V M N ⟧ᶜ = case ⟦ V ⟧ᵛ ⟦ M ⟧ᶜ ⟦ N ⟧ᶜ
  ⟦ I.push M N ⟧ᶜ   = push ⟦ M ⟧ᶜ ⟦ N ⟧ᶜ
  ⟦ I.app V W ⟧ᶜ    = app ⟦ V ⟧ᵛ ⟦ W ⟧ᵛ
  ⟦ I.rec V W ⟧ᶜ    = throw ⟦ V ⟧ᵛ ⟦ W ⟧ᵛ
  ⟦ I.inc M N ⟧ᶜ    = catch ⟦ M ⟧ᶜ ⟦ N ⟧ᶜ

⟦_⟧ˢ : I.Γ I.⊢ I.Δ → ⟦ I.Γ ⟧ˣ ⊢ ⟦ I.Δ ⟧ˣ
⟦ I.sub-ε ⟧ˢ      = sub-ε
⟦ I.sub-ex θ V ⟧ˢ = sub-ex ⟦ θ ⟧ˢ ⟦ V ⟧ᵛ

--------------------------------------------------------------------------
-- semantics

module _ (𝔐 : Model 𝕋) (R : Set) where

  private
    module LC = Inception.LamLamBar.CPS 𝕋 𝔐 R
    module IC = Inception.IncSum.Semantics 𝕋 𝔐 R
    module LS = Sem LC.⟦_⟧
    module IS = I.Sem IC.⟦_⟧

  ------------------------------------------------------------------------
  -- types and contexts

  ⟦-⟧-coh : LC.⟦ ⟦ I.X ⟧ ⟧ ≡ IC.⟦ I.X ⟧
  ⟦-⟧-coh {I.`𝟙}     = refl
  ⟦-⟧-coh {X I.`× Y} = cong₂ _×_ (⟦-⟧-coh {X}) (⟦-⟧-coh {Y})
  ⟦-⟧-coh {X I.`+ Y} = cong₂ _⊎_ (⟦-⟧-coh {X}) (⟦-⟧-coh {Y})
  ⟦-⟧-coh {X I.`⇒ Y} = cong₂ (λ A B → A → IC.K B) (⟦-⟧-coh {X}) (⟦-⟧-coh {Y})
  ⟦-⟧-coh {I.`ℓ}     = refl
  ⟦-⟧-coh {I.`𝓅}     = refl
  {-# REWRITE ⟦-⟧-coh #-}

  ⟦-⟧ˣ-coh : LS.⟦ ⟦ I.Γ ⟧ˣ ⟧ˣ ≡ IS.⟦ I.Γ ⟧ˣ
  ⟦-⟧ˣ-coh {I.ε}     = refl
  ⟦-⟧ˣ-coh {Γ I.∙ X} = cong (_× IC.⟦ X ⟧) (⟦-⟧ˣ-coh {Γ})
  {-# REWRITE ⟦-⟧ˣ-coh #-}

  ⟦_⟧ⁱ-coh : (i : I.Γ I.∋ I.X) → LS.⟦ ⟦ i ⟧ⁱ ⟧ᵐ ≡ IS.⟦ i ⟧ᵐ
  ⟦ I.here ⟧ⁱ-coh    = refl
  ⟦ I.there i ⟧ⁱ-coh = cong (proj₁ ；_) ⟦ i ⟧ⁱ-coh
  {-# REWRITE ⟦_⟧ⁱ-coh #-}

  ------------------------------------------------------------------------
  -- parameters

  private
    module LP = Inception.Param.Sem Ty `𝓅 𝕋 LC.⟦_⟧ 𝔐 (λ x → x)
    module IP = Inception.Param.Sem I.Ty I.`𝓅 𝕋 IC.⟦_⟧ 𝔐 (λ x → x)

  mutual
    tr-p-coh : (t : I.Γ I.⊢ᵖ) (γ : IS.⟦ I.Γ ⟧ˣ) → LP.⟦ tr-p t ⟧ᵖ γ ≡ IP.⟦ t ⟧ᵖ γ
    tr-p-coh (I.pvar i) γ   = cong-app ⟦ i ⟧ⁱ-coh γ
    tr-p-coh (I.pop o ts) γ = cong (Model.⟦_⟧ᵒ 𝔐 o) (tr-ps-coh ts γ)

    tr-ps-coh : {n : ℕ} (ts : Vec (I.Γ I.⊢ᵖ) n) (γ : IS.⟦ I.Γ ⟧ˣ) → LP.⟦ tr-ps ts ⟧ᵖˢ γ ≡ IP.⟦ ts ⟧ᵖˢ γ
    tr-ps-coh [] γ       = refl
    tr-ps-coh (t ∷ ts) γ = cong₂ _∷_ (tr-p-coh t γ) (tr-ps-coh ts γ)

  ------------------------------------------------------------------------
  -- values and computations

  mutual
    ⟦_⟧ᵛ-coh : (V : I.Γ I.⊢ᵛ I.X) → LC.⟦ ⟦ V ⟧ᵛ ⟧ᵛ ≡ IC.⟦ V ⟧ᵛ
    ⟦ I.var i ⟧ᵛ-coh    = refl
    ⟦ I.lam M ⟧ᵛ-coh    = cong curry ⟦ M ⟧ᶜ-coh
    ⟦ I.pair V W ⟧ᵛ-coh = cong₂ <_,_> ⟦ V ⟧ᵛ-coh ⟦ W ⟧ᵛ-coh
    ⟦ I.inl V ⟧ᵛ-coh    = cong (_； inj₁) ⟦ V ⟧ᵛ-coh
    ⟦ I.inr V ⟧ᵛ-coh    = cong (_； inj₂) ⟦ V ⟧ᵛ-coh
    ⟦ I.unit ⟧ᵛ-coh     = refl
    ⟦ I.param t ⟧ᵛ-coh  = funext (tr-p-coh t)

    ⟦_⟧ᶜ-coh : (M : I.Γ I.⊢ᶜ I.X) → LC.⟦ ⟦ M ⟧ᶜ ⟧ᶜ ≡ IC.⟦ M ⟧ᶜ
    ⟦ I.return V ⟧ᶜ-coh   = cong (λ f γ k → k (f γ)) ⟦ V ⟧ᵛ-coh
    ⟦ I.pm V M ⟧ᶜ-coh     = cong₂ (λ f g → < idf , f > ； assocl ； g) ⟦ V ⟧ᵛ-coh ⟦ M ⟧ᶜ-coh
    ⟦ I.case V M N ⟧ᶜ-coh = cong₃ (λ f g h → < idf , f > ； distl ； [ g , h ]′) ⟦ V ⟧ᵛ-coh ⟦ M ⟧ᶜ-coh ⟦ N ⟧ᶜ-coh
    ⟦ I.push M N ⟧ᶜ-coh   = cong₂ (λ f g γ k → f γ (λ a → g (γ , a) k)) ⟦ M ⟧ᶜ-coh ⟦ N ⟧ᶜ-coh
    ⟦ I.app V W ⟧ᶜ-coh    = cong₂ (λ f g γ → f γ (g γ)) ⟦ V ⟧ᵛ-coh ⟦ W ⟧ᵛ-coh
    ⟦ I.rec V W ⟧ᶜ-coh    = cong₂ (λ f g γ _ → f γ (g γ)) ⟦ V ⟧ᵛ-coh ⟦ W ⟧ᵛ-coh
    ⟦ I.inc M N ⟧ᶜ-coh    = cong₂ (λ f g γ k → f (γ , λ p → g (γ , p) k) k) ⟦ M ⟧ᶜ-coh ⟦ N ⟧ᶜ-coh

  {-# REWRITE ⟦_⟧ᵛ-coh ⟦_⟧ᶜ-coh #-}

  ------------------------------------------------------------------------
  -- soundness

  sound : I.Γ I.⊢ᶜ I.M ≈ I.N ∶ I.X → LC.⟦ ⟦ I.M ⟧ᶜ ⟧ᶜ ≡ LC.⟦ ⟦ I.N ⟧ᶜ ⟧ᶜ
  sound = IC.eqComp
