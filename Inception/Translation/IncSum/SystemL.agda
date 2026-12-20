open import Inception.Param.Theory using (Theory; Model)

module Inception.Translation.IncSum.SystemL (𝕋 : Theory) where

open import Data.Vec using (Vec; []; _∷_)
import Inception.IncSum.Semantics
import Inception.IncSum.Syntax 𝕋 as I
open import Inception.Prelude
open import Inception.SystemL.Syntax 𝕋
open ≡-Reasoning
import Inception.Param.Map
import Inception.Param.Sem
import Inception.SystemL.CBV

--------------------------------------------------------------------------
-- types and contexts

⟦_⟧ : I.Ty → Ty
⟦ I.`𝟙 ⟧     = `𝟙
⟦ X I.`× Y ⟧ = ⟦ X ⟧ `× ⟦ Y ⟧
⟦ X I.`+ Y ⟧ = ⟦ X ⟧ `+ ⟦ Y ⟧
⟦ X I.`⇒ Y ⟧ = ⟦ X ⟧ `⇒ ⟦ Y ⟧
⟦ I.`ℓ ⟧     = ¬ `𝓅
⟦ I.`𝓅 ⟧     = `𝓅

open import Inception.Ctx.Map ⟦_⟧ public
open Inception.Param.Map ⟦_⟧ I.`𝓅 𝕋 public using (tr-p; tr-ps)

--------------------------------------------------------------------------
-- values and computations

mutual
  ⟦_⟧ᵛ : I.Γ I.⊢ᵛ I.X → ⟦ I.Γ ⟧ˣ ⊢ᵛ ⟦ I.X ⟧ ∣ Δ
  ⟦ I.var i ⟧ᵛ    = var ⟦ i ⟧ⁱ
  ⟦ I.lam M ⟧ᵛ    = lam ⟦ M ⟧ᶜ
  ⟦ I.pair V W ⟧ᵛ = pair ⟦ V ⟧ᵛ ⟦ W ⟧ᵛ
  ⟦ I.inl V ⟧ᵛ    = inl ⟦ V ⟧ᵛ
  ⟦ I.inr V ⟧ᵛ    = inr ⟦ V ⟧ᵛ
  ⟦ I.unit ⟧ᵛ     = unit
  ⟦ I.param t ⟧ᵛ  = param (tr-p t)

  ⟦_⟧ᶜ : I.Γ I.⊢ᶜ I.X → ⟦ I.Γ ⟧ˣ ⊢ᵗ ⟦ I.X ⟧ ∣ Δ
  ⟦ I.return V ⟧ᶜ   = ret ⟦ V ⟧ᵛ
  ⟦ I.pm V M ⟧ᶜ     = letpv ⟦ V ⟧ᵛ ⟦ M ⟧ᶜ
  ⟦ I.case V M N ⟧ᶜ = casev ⟦ V ⟧ᵛ ⟦ M ⟧ᶜ ⟦ N ⟧ᶜ
  ⟦ I.push M N ⟧ᶜ   = lett ⟦ M ⟧ᶜ ⟦ N ⟧ᶜ
  ⟦ I.app V W ⟧ᶜ    = applyL ⟦ V ⟧ᵛ ⟦ W ⟧ᵛ
  ⟦ I.rec V W ⟧ᶜ    = throw ⟦ V ⟧ᵛ ⟦ W ⟧ᵛ
  ⟦ I.inc M N ⟧ᶜ    = catch ⟦ M ⟧ᶜ ⟦ N ⟧ᶜ

⟦_⟧ˢ : I.Γ I.⊢ I.Δ → ⟦ I.Γ ⟧ˣ ⊢ ⟦ I.Δ ⟧ˣ ∣ Δ
⟦ I.sub-ε ⟧ˢ      = sub-ε
⟦ I.sub-ex θ V ⟧ˢ = sub-ex ⟦ θ ⟧ˢ ⟦ V ⟧ᵛ

--------------------------------------------------------------------------
-- semantics

module _ (𝔐 : Model 𝕋) (R : Set) where

  private
    module LC = Inception.SystemL.CBV 𝕋 𝔐 R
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
    ⟦_⟧ᵛ-coh : (V : I.Γ I.⊢ᵛ I.X) (γ : IS.⟦ I.Γ ⟧ˣ) (κ : R ^ LS.⟦ Δ ⟧ˣ̃)
             → LC.⟦ ⟦ V ⟧ᵛ ⟧ᵛ (γ , κ) ≡ IC.⟦ V ⟧ᵛ γ
    ⟦ I.var i ⟧ᵛ-coh γ κ    = refl
    ⟦ I.lam M ⟧ᵛ-coh γ κ    = funext λ a → funext λ k → ⟦ M ⟧ᶜ-coh (γ , a) κ k
    ⟦ I.pair V W ⟧ᵛ-coh γ κ = cong₂ _,_ (⟦ V ⟧ᵛ-coh γ κ) (⟦ W ⟧ᵛ-coh γ κ)
    ⟦ I.inl V ⟧ᵛ-coh γ κ    = cong inj₁ (⟦ V ⟧ᵛ-coh γ κ)
    ⟦ I.inr V ⟧ᵛ-coh γ κ    = cong inj₂ (⟦ V ⟧ᵛ-coh γ κ)
    ⟦ I.unit ⟧ᵛ-coh γ κ     = refl
    ⟦ I.param t ⟧ᵛ-coh γ κ  = tr-p-coh t γ

    ⟦_⟧ᶜ-coh : (M : I.Γ I.⊢ᶜ I.X) (γ : IS.⟦ I.Γ ⟧ˣ) (κ : R ^ LS.⟦ Δ ⟧ˣ̃) (k : R ^ IC.⟦ I.X ⟧)
             → LC.⟦ ⟦ M ⟧ᶜ ⟧ᵗ (γ , κ) k ≡ IC.⟦ M ⟧ᶜ γ k
    ⟦ I.return V ⟧ᶜ-coh γ κ k = cong k (⟦ V ⟧ᵛ-coh γ κ)
    ⟦ I.pm V M ⟧ᶜ-coh γ κ k = begin
        LC.⟦ ⟦ I.pm V M ⟧ᶜ ⟧ᵗ (γ , κ) k
      ≡⟨ ⟦ M ⟧ᶜ-coh _ _ k ⟩
        IC.⟦ M ⟧ᶜ ((γ , proj₁ (LC.⟦ ⟦ V ⟧ᵛ ⟧ᵛ (γ , κ))) , proj₂ (LC.⟦ ⟦ V ⟧ᵛ ⟧ᵛ (γ , κ))) k
      ≡⟨ cong₂ (λ a b → IC.⟦ M ⟧ᶜ ((γ , a) , b) k) (cong proj₁ (⟦ V ⟧ᵛ-coh γ _)) (cong proj₂ (⟦ V ⟧ᵛ-coh γ _)) ⟩
        IC.⟦ I.pm V M ⟧ᶜ γ k
      ∎
    ⟦ I.case V M N ⟧ᶜ-coh γ κ k = begin
        LC.⟦ ⟦ I.case V M N ⟧ᶜ ⟧ᵗ (γ , κ) k
      ≡⟨ cong [ _ , _ ]′ (⟦ V ⟧ᵛ-coh γ _) ⟩
        [ (λ a → LC.⟦ ⟦ M ⟧ᶜ ⟧ᵗ ((γ , a) , κ) k) , (λ b → LC.⟦ ⟦ N ⟧ᶜ ⟧ᵗ ((γ , b) , κ) k) ]′ (IC.⟦ V ⟧ᵛ γ)
      ≡⟨ cong₂ (λ f g → [ f , g ]′ (IC.⟦ V ⟧ᵛ γ)) (funext λ a → ⟦ M ⟧ᶜ-coh (γ , a) _ k) (funext λ b → ⟦ N ⟧ᶜ-coh (γ , b) _ k) ⟩
        [ (λ a → IC.⟦ M ⟧ᶜ (γ , a) k) , (λ b → IC.⟦ N ⟧ᶜ (γ , b) k) ]′ (IC.⟦ V ⟧ᵛ γ)
      ≡⟨ distl-[ IC.⟦ M ⟧ᶜ , IC.⟦ N ⟧ᶜ ] γ (IC.⟦ V ⟧ᵛ γ) k ⟩
        IC.⟦ I.case V M N ⟧ᶜ γ k
      ∎
    ⟦ I.push M N ⟧ᶜ-coh γ κ k = begin
        LC.⟦ ⟦ I.push M N ⟧ᶜ ⟧ᵗ (γ , κ) k
      ≡⟨ ⟦ M ⟧ᶜ-coh γ _ _ ⟩
        IC.⟦ M ⟧ᶜ γ (λ a → LC.⟦ ⟦ N ⟧ᶜ ⟧ᵗ ((γ , a) , κ) k)
      ≡⟨ cong (IC.⟦ M ⟧ᶜ γ) (funext λ a → ⟦ N ⟧ᶜ-coh (γ , a) _ k) ⟩
        IC.⟦ I.push M N ⟧ᶜ γ k
      ∎
    ⟦ I.app V W ⟧ᶜ-coh γ κ k = cong₂ (λ f a → f a k) (⟦ V ⟧ᵛ-coh γ _) (⟦ W ⟧ᵛ-coh γ _)
    ⟦ I.rec V W ⟧ᶜ-coh γ κ k = cong₂ (λ f a → f a) (⟦ V ⟧ᵛ-coh γ _) (⟦ W ⟧ᵛ-coh γ _)
    ⟦ I.inc M N ⟧ᶜ-coh γ κ k = begin
        LC.⟦ ⟦ I.inc M N ⟧ᶜ ⟧ᵗ (γ , κ) k
      ≡⟨ ⟦ M ⟧ᶜ-coh _ _ k ⟩
        IC.⟦ M ⟧ᶜ (γ , λ p → LC.⟦ ⟦ N ⟧ᶜ ⟧ᵗ ((γ , p) , κ) k) k
      ≡⟨ cong (λ h → IC.⟦ M ⟧ᶜ (γ , h) k) (funext λ p → ⟦ N ⟧ᶜ-coh (γ , p) _ k) ⟩
        IC.⟦ I.inc M N ⟧ᶜ γ k
      ∎

  ------------------------------------------------------------------------
  -- soundness

  module _ {Δ : Ctx} where
    private
      ⟦_⟧ᵗ : I.Γ I.⊢ᶜ I.X → ⟦ I.Γ ⟧ˣ ⊢ᵗ ⟦ I.X ⟧ ∣ Δ
      ⟦_⟧ᵗ = ⟦_⟧ᶜ

    sound : I.Γ I.⊢ᶜ I.M ≈ I.N ∶ I.X → LC.⟦ ⟦ I.M ⟧ᵗ ⟧ᵗ ≡ LC.⟦ ⟦ I.N ⟧ᵗ ⟧ᵗ
    sound {M = M} {N = N} p =
      funext λ { (γ , κ) → funext λ k → begin
          LC.⟦ ⟦ M ⟧ᵗ ⟧ᵗ (γ , κ) k
        ≡⟨ ⟦ M ⟧ᶜ-coh γ κ k ⟩
          IC.⟦ M ⟧ᶜ γ k
        ≡⟨ cong (λ f → f γ k) (IC.eqComp p) ⟩
          IC.⟦ N ⟧ᶜ γ k
        ≡⟨ ⟦ N ⟧ᶜ-coh γ κ k ⟨
          LC.⟦ ⟦ N ⟧ᵗ ⟧ᵗ (γ , κ) k
        ∎ }
