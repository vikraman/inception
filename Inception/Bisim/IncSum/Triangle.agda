open import Inception.Param.Theory using (Theory; Model)

module Inception.Bisim.IncSum.Triangle (𝕋 : Theory) where

import Inception.Bisim.IncSum.SystemL
import Inception.IncSum.Machine
import Inception.IncSum.Semantics
import Inception.IncSum.Syntax 𝕋 as I
import Inception.LamLamBar.CPS
open import Inception.Prelude
import Inception.SystemL.CBV
open import Inception.SystemL.SN 𝕋 using (↦*→≈)
open import Inception.SystemL.Syntax 𝕋
import Inception.Translation.IncSum.LamLamBar
import Inception.Translation.IncSum.SystemL
import Inception.Translation.IncSum.Triangle
import Inception.Translation.LamLamBar.SystemL

private
  module B  = Inception.Bisim.IncSum.SystemL 𝕋
  module LS = Inception.Translation.LamLamBar.SystemL 𝕋
  module IL = Inception.Translation.IncSum.LamLamBar 𝕋
  module IS = Inception.Translation.IncSum.SystemL 𝕋
  module T  = Inception.Translation.IncSum.Triangle 𝕋

module _ {ℛ : I.Ty} where

  private
    module M = Inception.IncSum.Machine 𝕋 ℛ

  ------------------------------------------------------------------------
  -- syntax

  -- the machine also agrees with the composite translation, up to ≈
  --
  --   ⟨ LS.⟦ IL.⟦ M ⟧ ⟧ ∣ α ⟩ ──≈── ⟨ IS.⟦ M ⟧ ∣ α ⟩
  --          ┊                             │
  --          ≈                             ↦* (exec-coh)
  --          ↓                             ↓
  --   ⟨ ⟦ 𝐖 ⟧ⱽ ∣ α ⟩ ──────=─────── ⟨ ⟦ 𝐖 ⟧ⱽ ∣ α ⟩
  --
  -- the top ≈ is the translation triangle
  exec-∘-coh : (M : I.ε I.⊢ᶜ ℛ)
             → ε ⊢ cut IS.⟦ ℛ ⟧ LS.⟦ IL.⟦ M ⟧ᶜ ⟧ᶜ (covar here) ≈ cut IS.⟦ ℛ ⟧ (ret B.⟦ M.exec M .proj₂ .proj₁ ⟧ⱽ) (covar here) ⊣ B.Δ₀
  exec-∘-coh M = ≈-trans (cut-cong T.⟦ M ⟧ᶜ-∘ ≈-refl) (↦*→≈ (B.exec-coh M))

  ------------------------------------------------------------------------
  -- semantics

  module _ (𝔐 : Model 𝕋) (R : Set) where

    private
      module LC = Inception.SystemL.CBV 𝕋 𝔐 R
      module LL = Inception.LamLamBar.CPS 𝕋 𝔐 R
      module IC = Inception.IncSum.Semantics 𝕋 𝔐 R

    -- LamLamBar CPS agrees with IncSum CPS, hence with the machine
    --
    --   M ──────IL────── IL.⟦ M ⟧
    --   │                    │
    --   IC.⟦_⟧ᶜ tt           LL.⟦_⟧ᶜ tt
    --   ↓                    ↓
    --   λ k → k a ──=─── λ k → k a
    --
    -- both send k to k a, a = LC.⟦ ⟦ 𝐖 ⟧ⱽ ⟧ᵛ
    exec-∘-sound : (M : I.ε I.⊢ᶜ ℛ) (k : R ^ IC.⟦ ℛ ⟧)
                 → LL.⟦ IL.⟦ M ⟧ᶜ ⟧ᶜ tt k ≡ k (LC.⟦ B.⟦ M.exec M .proj₂ .proj₁ ⟧ⱽ ⟧ᵛ (tt , [ (λ ()) , k ]′))
    exec-∘-sound M k = trans (cong (λ f → f tt k) (IL.⟦_⟧ᶜ-coh 𝔐 R M)) (B.exec-sound 𝔐 R M k)
