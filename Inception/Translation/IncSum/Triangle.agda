open import Inception.Param.Theory using (Theory)

module Inception.Translation.IncSum.Triangle (𝕋 : Theory) where

open import Data.Vec using (Vec; []; _∷_)
import Inception.IncSum.Syntax 𝕋 as I
import Inception.LamLamBar.Syntax 𝕋 as L
open import Inception.Prelude
import Inception.SystemL.Equations 𝕋 as E
import Inception.SystemL.Syntax 𝕋 as S
import Inception.Translation.IncSum.LamLamBar
import Inception.Translation.IncSum.SystemL
import Inception.Translation.LamLamBar.SystemL

private
  module LS = Inception.Translation.LamLamBar.SystemL 𝕋
  module IL = Inception.Translation.IncSum.LamLamBar 𝕋
  module IS = Inception.Translation.IncSum.SystemL 𝕋

--------------------------------------------------------------------------
-- types and contexts

⟦-⟧-∘-η : LS.⟦ IL.⟦ I.X ⟧ ⟧ ≡ IS.⟦ I.X ⟧
⟦-⟧-∘-η {I.`𝟙}     = refl
⟦-⟧-∘-η {X I.`× Y} = cong₂ S._`×_ (⟦-⟧-∘-η {X}) (⟦-⟧-∘-η {Y})
⟦-⟧-∘-η {X I.`+ Y} = cong₂ S._`+_ (⟦-⟧-∘-η {X}) (⟦-⟧-∘-η {Y})
⟦-⟧-∘-η {X I.`⇒ Y} = cong₂ S._`⇒_ (⟦-⟧-∘-η {X}) (⟦-⟧-∘-η {Y})
⟦-⟧-∘-η {I.`ℓ}     = refl
⟦-⟧-∘-η {I.`𝓅}     = refl
{-# REWRITE ⟦-⟧-∘-η #-}

⟦-⟧ˣ-∘-η : LS.⟦ IL.⟦ I.Γ ⟧ˣ ⟧ˣ ≡ IS.⟦ I.Γ ⟧ˣ
⟦-⟧ˣ-∘-η {I.ε}     = refl
⟦-⟧ˣ-∘-η {Γ I.∙ X} = cong (S._∙ IS.⟦ X ⟧) (⟦-⟧ˣ-∘-η {Γ})
{-# REWRITE ⟦-⟧ˣ-∘-η #-}

⟦_⟧ⁱ-∘-η : (i : I.Γ I.∋ I.X) → LS.⟦ IL.⟦ i ⟧ⁱ ⟧ⁱ ≡ IS.⟦ i ⟧ⁱ
⟦ I.here ⟧ⁱ-∘-η    = refl
⟦ I.there i ⟧ⁱ-∘-η = cong S.there ⟦ i ⟧ⁱ-∘-η
{-# REWRITE ⟦_⟧ⁱ-∘-η #-}

mutual
  tr-p-∘-η : (t : I.Γ I.⊢ᵖ) → LS.tr-p (IL.tr-p t) ≡ IS.tr-p t
  tr-p-∘-η (I.pvar i)   = cong S.pvar ⟦ i ⟧ⁱ-∘-η
  tr-p-∘-η (I.pop o ts) = cong (S.pop o) (tr-ps-∘-η ts)

  tr-ps-∘-η : {n : ℕ} (ts : Vec (I.Γ I.⊢ᵖ) n) → LS.tr-ps (IL.tr-ps ts) ≡ IS.tr-ps ts
  tr-ps-∘-η []       = refl
  tr-ps-∘-η (t ∷ ts) = cong₂ _∷_ (tr-p-∘-η t) (tr-ps-∘-η ts)

{-# REWRITE tr-p-∘-η tr-ps-∘-η #-}

--------------------------------------------------------------------------
-- values and computations

module _ {Δ : S.Ctx} where
  private
    ⟦_⟧ᵛ : L.Γ L.⊢ᵛ L.X → LS.⟦ L.Γ ⟧ˣ S.⊢ᵛ LS.⟦ L.X ⟧ ∣ Δ
    ⟦_⟧ᵛ = LS.⟦_⟧ᵛ

    ⟦_⟧ᵗ : L.Γ L.⊢ᶜ L.X → LS.⟦ L.Γ ⟧ˣ S.⊢ᵗ LS.⟦ L.X ⟧ ∣ Δ
    ⟦_⟧ᵗ = LS.⟦_⟧ᶜ

  mutual
    ⟦_⟧ᵛ-∘ : (V : I.Γ I.⊢ᵛ I.X) → IS.⟦ I.Γ ⟧ˣ S.⊢ᵛ ⟦ IL.⟦ V ⟧ᵛ ⟧ᵛ ≈ IS.⟦ V ⟧ᵛ ∶ IS.⟦ I.X ⟧ ∣ Δ
    ⟦ I.var i ⟧ᵛ-∘    = S.≈-refl
    ⟦ I.lam M ⟧ᵛ-∘    = S.lam-cong ⟦ M ⟧ᶜ-∘
    ⟦ I.pair V W ⟧ᵛ-∘ = S.pair-cong ⟦ V ⟧ᵛ-∘ ⟦ W ⟧ᵛ-∘
    ⟦ I.inl V ⟧ᵛ-∘    = S.inl-cong ⟦ V ⟧ᵛ-∘
    ⟦ I.inr V ⟧ᵛ-∘    = S.inr-cong ⟦ V ⟧ᵛ-∘
    ⟦ I.unit ⟧ᵛ-∘     = S.≈-refl
    ⟦ I.param t ⟧ᵛ-∘  = S.≈-refl

    ⟦_⟧ᶜ-∘ : (M : I.Γ I.⊢ᶜ I.X) → IS.⟦ I.Γ ⟧ˣ S.⊢ᵗ ⟦ IL.⟦ M ⟧ᶜ ⟧ᵗ ≈ IS.⟦ M ⟧ᶜ ∶ IS.⟦ I.X ⟧ ∣ Δ
    ⟦ I.return V ⟧ᶜ-∘   = S.ret-cong ⟦ V ⟧ᵛ-∘
    ⟦ I.pm V M ⟧ᶜ-∘     = E.letpv-cong ⟦ V ⟧ᵛ-∘ ⟦ M ⟧ᶜ-∘
    ⟦ I.case V M N ⟧ᶜ-∘ = E.casev-cong ⟦ V ⟧ᵛ-∘ ⟦ M ⟧ᶜ-∘ ⟦ N ⟧ᶜ-∘
    ⟦ I.push M N ⟧ᶜ-∘   = E.lett-cong ⟦ M ⟧ᶜ-∘ ⟦ N ⟧ᶜ-∘
    ⟦ I.app V W ⟧ᶜ-∘    = E.applyL-cong ⟦ V ⟧ᵛ-∘ ⟦ W ⟧ᵛ-∘
    ⟦ I.rec V W ⟧ᶜ-∘    = S.≈-trans (E.coapp-throw ⟦ IL.⟦ V ⟧ᵛ ⟧ᵛ ⟦ IL.⟦ W ⟧ᵛ ⟧ᵛ) (E.throw-cong ⟦ V ⟧ᵛ-∘ ⟦ W ⟧ᵛ-∘)
    ⟦ I.inc M N ⟧ᶜ-∘    = S.≈-trans (E.colam-catch ⟦ IL.⟦ M ⟧ᶜ ⟧ᵗ ⟦ IL.⟦ N ⟧ᶜ ⟧ᵗ) (E.catch-cong ⟦ M ⟧ᶜ-∘ ⟦ N ⟧ᶜ-∘)
