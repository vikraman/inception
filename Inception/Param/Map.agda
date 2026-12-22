open import Inception.Param.Theory using (Theory)

module Inception.Param.Map {Ty₁ Ty₂ : Set} (⟦_⟧ : Ty₁ → Ty₂) (𝓅 : Ty₁) (𝕋 : Theory) where

open import Data.Nat using (ℕ)
open import Data.Vec using (Vec; []; _∷_)
import Inception.Ctx
open import Inception.Ctx.Map ⟦_⟧
import Inception.Param
open import Inception.Prelude

private
  module Src = Inception.Ctx Ty₁
  module Tgt = Inception.Ctx Ty₂
  module S = Inception.Param Ty₁ 𝓅 𝕋
  module D = Inception.Param Ty₂ ⟦ 𝓅 ⟧ 𝕋

  variable
    n : ℕ

--------------------------------------------------------------------------
-- translation of parameters

mutual
  tr-p : Src.Γ S.⊢ᵖ → ⟦ Src.Γ ⟧ˣ D.⊢ᵖ
  tr-p (S.pvar i)   = D.pvar ⟦ i ⟧ⁱ
  tr-p (S.pop o ts) = D.pop o (tr-ps ts)

  tr-ps : Vec (Src.Γ S.⊢ᵖ) n → Vec (⟦ Src.Γ ⟧ˣ D.⊢ᵖ) n
  tr-ps []       = []
  tr-ps (t ∷ ts) = tr-p t ∷ tr-ps ts

mutual
  tr-p-wk-η : (π : Src.Γ Src.⊇ Src.Δ) (t : Src.Δ S.⊢ᵖ) → tr-p (S.wk-p π t) ≡ D.wk-p ⟦ π ⟧ʷ (tr-p t)
  tr-p-wk-η π (S.pvar i)   = refl
  tr-p-wk-η π (S.pop o ts) = cong (D.pop o) (tr-ps-wk-η π ts)

  tr-ps-wk-η : (π : Src.Γ Src.⊇ Src.Δ) (ts : Vec (Src.Δ S.⊢ᵖ) n) → tr-ps (S.wk-ps π ts) ≡ D.wk-ps ⟦ π ⟧ʷ (tr-ps ts)
  tr-ps-wk-η π []       = refl
  tr-ps-wk-η π (t ∷ ts) = cong₂ _∷_ (tr-p-wk-η π t) (tr-ps-wk-η π ts)

{-# REWRITE tr-p-wk-η tr-ps-wk-η #-}
