open import Inception.Param.Theory using (Theory)

module Inception.SystemL.SN (𝕋 : Theory) where

open import Inception.Prelude
open ≡-Reasoning
open import Inception.Rewriting
open import Inception.SystemL.Syntax 𝕋

--------------------------------------------------------------------------
-- step relation on commands

infix 5 _↦_

data _↦_ {Γ Δ : Ctx} : Γ ⊢ Δ → Γ ⊢ Δ → Set where

  μ-step   : {X : Ty} {C : Γ ⊢ (Δ ∙ X)} {K : Γ ∣ X ⊢ᵏ Δ}
           → cut X (μ C) K ↦ letc K C

  μ̃-step   : {X : Ty} {V : Γ ⊢ᵛ X ∣ Δ} {C : (Γ ∙ X) ⊢ Δ}
           → cut X (ret V) (μ̃ C) ↦ letvc V C

  app-step : {X Y : Ty} {M : (Γ ∙ X) ⊢ᵗ Y ∣ Δ} {V : Γ ⊢ᵛ X ∣ Δ} {K : Γ ∣ Y ⊢ᵏ Δ}
           → cut (X `⇒ Y) (ret (lam M)) (app V K) ↦ cut Y (letv V M) K

  fst-step : {X Y : Ty} {V : Γ ⊢ᵛ X ∣ Δ} {W : Γ ⊢ᵛ Y ∣ Δ} {K : Γ ∣ X ⊢ᵏ Δ}
           → cut (X `× Y) (ret (pair V W)) (fst K) ↦ cut X (ret V) K

  snd-step : {X Y : Ty} {V : Γ ⊢ᵛ X ∣ Δ} {W : Γ ⊢ᵛ Y ∣ Δ} {K : Γ ∣ Y ⊢ᵏ Δ}
           → cut (X `× Y) (ret (pair V W)) (snd K) ↦ cut Y (ret W) K

  inl-step : {X Y : Ty} {V : Γ ⊢ᵛ X ∣ Δ} {K : Γ ∣ X ⊢ᵏ Δ} {L : Γ ∣ Y ⊢ᵏ Δ}
           → cut (X `+ Y) (ret (inl V)) (case K L) ↦ cut X (ret V) K

  inr-step : {X Y : Ty} {W : Γ ⊢ᵛ Y ∣ Δ} {K : Γ ∣ X ⊢ᵏ Δ} {L : Γ ∣ Y ⊢ᵏ Δ}
           → cut (X `+ Y) (ret (inr W)) (case K L) ↦ cut Y (ret W) L

  pass-step : {X : Ty} {K : Γ ∣ X ⊢ᵏ Δ} {V : Γ ⊢ᵛ X ∣ Δ}
            → cut (¬ X) (ret (cont K)) (pass V) ↦ cut X (ret V) K

--------------------------------------------------------------------------
-- accessibility

open module Rew {Γ Δ : Ctx} = Reduction (_↦_ {Γ = Γ} {Δ = Δ}) public
  renaming (_~>*_ to infix 5 _↦*_)

↦-det : {Γ Δ : Ctx} → Deterministic {Γ} {Δ}
↦-det μ-step   μ-step   = refl
↦-det μ̃-step   μ̃-step   = refl
↦-det app-step app-step = refl
↦-det fst-step fst-step = refl
↦-det snd-step snd-step = refl
↦-det inl-step inl-step = refl
↦-det inr-step inr-step = refl
↦-det pass-step pass-step = refl

--------------------------------------------------------------------------
-- reducibility candidates

Redᵛ  : (X : Ty) {Γ Δ : Ctx} → Γ ⊢ᵛ X ∣ Δ → Set
CoRedᵏ : (X : Ty) {Γ Δ : Ctx} → Γ ∣ X ⊢ᵏ Δ → Set

Redᵛ `⊥        V = ⊤
Redᵛ `𝟙     V    = ⊤
Redᵛ `𝓅       V              = ⊤
Redᵛ (¬ X)     (var i)    = ⊤
Redᵛ (¬ X)     (cont K)   = CoRedᵏ X K
Redᵛ (X `× Y)  (var i)    = ⊤
Redᵛ (X `× Y)  (pair V W) = Redᵛ X V × Redᵛ Y W
Redᵛ (X `+ Y)  (var i)    = ⊤
Redᵛ (X `+ Y)  (inl V)    = Redᵛ X V
Redᵛ (X `+ Y)  (inr W)    = Redᵛ Y W
Redᵛ (X `⇒ Y)  (var i)    = ⊤
Redᵛ (X `⇒ Y) {Γ} {Δ} (lam M) =
  ∀ {Ψ Ξ} (π : Ψ ⊇ Γ) (ρ : Ξ ⊇ Δ) {W : Ψ ⊢ᵛ X ∣ Ξ} {K : Ψ ∣ Y ⊢ᵏ Ξ}
  → Redᵛ X W → CoRedᵏ Y K → SN (cut Y (letv W (wk-tm (wk-cong π) ρ M)) K)

CoRedᵏ X         (covar i)    = ⊤
CoRedᵏ X {Γ} {Δ} (μ̃ C)       =
  ∀ {Ψ Ξ} (π : Ψ ⊇ Γ) (ρ : Ξ ⊇ Δ) {V : Ψ ⊢ᵛ X ∣ Ξ}
  → Redᵛ X V → SN (sub-cmd (sub-ex sub-id V) cosub-id (wk-cmd (wk-cong π) ρ C))
CoRedᵏ `⊥        tp         = ⊤
CoRedᵏ (X `× Y)  (fst K)    = CoRedᵏ X K
CoRedᵏ (X `× Y)  (snd K)    = CoRedᵏ Y K
CoRedᵏ (X `+ Y)  (case K L) = CoRedᵏ X K × CoRedᵏ Y L
CoRedᵏ (X `⇒ Y)  (app V K)  = Redᵛ X V × CoRedᵏ Y K
CoRedᵏ (¬ X)     (pass V)   = Redᵛ X V

--------------------------------------------------------------------------
-- weakening preserves reducibility

Red-wk : (X : Ty) {Γ Δ Ψ Ξ : Ctx} (π : Ψ ⊇ Γ) (ρ : Ξ ⊇ Δ) {V : Γ ⊢ᵛ X ∣ Δ}
       → Redᵛ X V → Redᵛ X (wk-val π ρ V)
CoRed-wk : (X : Ty) {Γ Δ Ψ Ξ : Ctx} (π : Ψ ⊇ Γ) (ρ : Ξ ⊇ Δ) {K : Γ ∣ X ⊢ᵏ Δ}
         → CoRedᵏ X K → CoRedᵏ X (wk-cotm π ρ K)

Red-wk `⊥        π ρ r = tt
Red-wk `𝟙     π ρ r    = tt
Red-wk `𝓅       π ρ r = tt
Red-wk (¬ X) π ρ {V = var i}  r  = tt
Red-wk (¬ X) π ρ {V = cont K} rk = CoRed-wk X π ρ {K = K} rk
Red-wk (X `× Y) π ρ {V = var i}    r        = tt
Red-wk (X `× Y) π ρ {V = pair V W} (rv , rw) = Red-wk X π ρ rv , Red-wk Y π ρ rw
Red-wk (X `+ Y) π ρ {V = var i}  r  = tt
Red-wk (X `+ Y) π ρ {V = inl V}  rv = Red-wk X π ρ rv
Red-wk (X `+ Y) π ρ {V = inr W}  rw = Red-wk Y π ρ rw
Red-wk (X `⇒ Y) π ρ {V = var i}  r = tt
Red-wk (X `⇒ Y) {Γ} {Δ} π ρ {V = lam M} f =
  λ π₁ σ rw rk → f (wk-trans π₁ π) (wk-trans σ ρ) rw rk

CoRed-wk X             π ρ {K = covar i}   r  = tt
CoRed-wk `⊥            π ρ {K = tp}        r  = tt
CoRed-wk (X `× Y)      π ρ {K = fst K}     r  = CoRed-wk X π ρ {K = K} r
CoRed-wk (X `× Y)      π ρ {K = snd K}     r  = CoRed-wk Y π ρ {K = K} r
CoRed-wk (X `+ Y)      π ρ {K = case K L} (r₁ , r₂) = CoRed-wk X π ρ {K = K} r₁ , CoRed-wk Y π ρ {K = L} r₂
CoRed-wk (X `⇒ Y)      π ρ {K = app V K}   (rv , rk)  = Red-wk X π ρ rv , CoRed-wk Y π ρ {K = K} rk
CoRed-wk (¬ X)         π ρ {K = pass V}    rv  = Red-wk X π ρ rv
CoRed-wk X {Γ} {Δ} π ρ {K = μ̃ C} f =
  λ π₁ σ rv → f (wk-trans π₁ π) (wk-trans σ ρ) rv

--------------------------------------------------------------------------
-- orthogonality

Ortho-μ̃ : {X : Ty} {Γ Δ : Ctx} {V : Γ ⊢ᵛ X ∣ Δ} {C : (Γ ∙ X) ⊢ Δ}
        → Redᵛ X V → CoRedᵏ X (μ̃ C) → SN (cut X (ret V) (μ̃ C))
Ortho-μ̃ {V = V} {M} rv rk =
  sn (λ { μ̃-step → rk wk-id wk-id rv })

Ortho : {X : Ty} {Γ Δ : Ctx} {V : Γ ⊢ᵛ X ∣ Δ} {K : Γ ∣ X ⊢ᵏ Δ}
      → Redᵛ X V → CoRedᵏ X K → SN (cut X (ret V) K)
Ortho {X} {V = var i} {K = covar j} rv rk = sn λ ()
Ortho {`⊥} {V = var i} {K = μ̃ C} rv rk = Ortho-μ̃ rv rk
Ortho {`⊥} {V = var i} {K = tp} rv rk = sn λ ()
Ortho {`𝟙} {V = var i} {K = μ̃ C} rv rk = Ortho-μ̃ rv rk
Ortho {`𝟙} {V = unit} {K = covar i} rv rk = sn λ ()
Ortho {`𝟙} {V = unit} {K = μ̃ C} rv rk = Ortho-μ̃ rv rk
Ortho {`𝓅} {V = var i} {K = μ̃ C} rv rk = Ortho-μ̃ rv rk
Ortho {`𝓅} {V = param t} {K = covar i} rv rk = sn λ ()
Ortho {`𝓅} {V = param t} {K = μ̃ C} rv rk = Ortho-μ̃ rv rk
Ortho {¬ X} {V = var i} {K = pass W} rv rk = sn λ ()
Ortho {¬ X} {V = var i} {K = μ̃ C} rv rk = Ortho-μ̃ rv rk
Ortho {¬ X} {V = cont K} {K = covar i} rv rk = sn λ ()
Ortho {¬ X} {V = cont K} {K = pass W} rk rw = sn λ { pass-step → Ortho rw rk }
Ortho {¬ X} {V = cont K} {K = μ̃ C} rv rk = Ortho-μ̃ rv rk
Ortho {X `× Y} {V = var i} {K = fst K} rv rk = sn λ ()
Ortho {X `× Y} {V = var i} {K = snd K} rv rk = sn λ ()
Ortho {X `× Y} {V = var i} {K = μ̃ C} rv rk = Ortho-μ̃ rv rk
Ortho {X `× Y} {V = pair V W} {K = covar i} rv rk = sn λ ()
Ortho {X `× Y} {V = pair V W} {K = fst K} (rv , rw) rk = sn λ { fst-step → Ortho rv rk }
Ortho {X `× Y} {V = pair V W} {K = snd K} (rv , rw) rk = sn λ { snd-step → Ortho rw rk }
Ortho {X `× Y} {V = pair V W} {K = μ̃ C} rv rk = Ortho-μ̃ rv rk
Ortho {X `⇒ Y} {V = var i} {K = app W K} rv rk = sn λ ()
Ortho {X `⇒ Y} {V = var i} {K = μ̃ C} rv rk = Ortho-μ̃ rv rk
Ortho {X `⇒ Y} {V = lam M} {K = covar i} rv rk = sn λ ()
Ortho {X `⇒ Y} {V = lam M} {K = app W K} rv (rw , rk) =
  sn λ { app-step → rv wk-id wk-id rw rk }
Ortho {X `⇒ Y} {V = lam M} {K = μ̃ C} rv rk = Ortho-μ̃ {V = lam M} rv rk
Ortho {X `+ Y} {V = var i} {K = case K L} rv rk = sn λ ()
Ortho {X `+ Y} {V = var i} {K = μ̃ C} rv rk = Ortho-μ̃ rv rk
Ortho {X `+ Y} {V = inl V} {K = covar i} rv rk = sn λ ()
Ortho {X `+ Y} {V = inl V} {K = case K L} rv (ra , rb) = sn λ { inl-step → Ortho rv ra }
Ortho {X `+ Y} {V = inl V} {K = μ̃ C} rv rk = Ortho-μ̃ rv rk
Ortho {X `+ Y} {V = inr V} {K = covar i} rv rk = sn λ ()
Ortho {X `+ Y} {V = inr V} {K = case K L} rv (ra , rb) = sn λ { inr-step → Ortho rv rb }
Ortho {X `+ Y} {V = inr V} {K = μ̃ C} rv rk = Ortho-μ̃ rv rk

--------------------------------------------------------------------------
-- fundamental lemma

record RedSub {Γ Δ Ψ : Ctx} (θ : Γ ⊢ Ψ ∣ Δ) : Set where
  field red : {X : Ty} (i : Ψ ∋ X) → Redᵛ X (sub-mem θ i)
open RedSub

record CoRedSub {Γ Δ Ξ : Ctx} (φ : Γ ∣ Ξ ⊢ Δ) : Set where
  field cored : {X : Ty} (i : Ξ ∋ X) → CoRedᵏ X (sub-mem φ i)
open CoRedSub

RedSub-wk : {Γ Δ Ψ Ξ Γ₁ : Ctx} (π : Ψ ⊇ Γ) (ρ : Ξ ⊇ Δ) {θ : Γ ⊢ Γ₁ ∣ Δ} → RedSub θ → RedSub (sub-wk π ρ θ)
RedSub-wk π ρ {θ} rθ .red {X} i = Red-wk X π ρ (rθ .red i)

CoRedSub-wk : {Γ Δ Ψ Ξ Δ₁ : Ctx} (π : Ψ ⊇ Γ) (ρ : Ξ ⊇ Δ) {φ : Γ ∣ Δ₁ ⊢ Δ} → CoRedSub φ → CoRedSub (cosub-wk π ρ φ)
CoRedSub-wk π ρ {φ} rφ .cored {X} i = CoRed-wk X π ρ {K = sub-mem φ i} (rφ .cored i)

RedSub-ext : {Γ Δ Ψ : Ctx} {X : Ty} {θ : Γ ⊢ Ψ ∣ Δ} {V : Γ ⊢ᵛ X ∣ Δ} → RedSub θ → Redᵛ X V → RedSub (sub-ex θ V)
RedSub-ext rθ rv .red here = rv
RedSub-ext rθ rv .red (there i) = rθ .red i

CoRedSub-ext : {Γ Δ Ξ : Ctx} {X : Ty} {φ : Γ ∣ Ξ ⊢ Δ} {K : Γ ∣ X ⊢ᵏ Δ} → CoRedSub φ → CoRedᵏ X K → CoRedSub (sub-ex φ K)
CoRedSub-ext rφ rk .cored here = rk
CoRedSub-ext rφ rk .cored (there i) = rφ .cored i

Fundamental-cmd : {Γ Δ Ψ Ξ : Ctx} (θ : Γ ⊢ Ψ ∣ Δ) (φ : Γ ∣ Ξ ⊢ Δ)
                → RedSub θ → CoRedSub φ → (C : Ψ ⊢ Ξ) → SN (sub-cmd θ φ C)
Fundamental-val : {Γ Δ Ψ Ξ : Ctx} {X : Ty} (θ : Γ ⊢ Ψ ∣ Δ) (φ : Γ ∣ Ξ ⊢ Δ)
                → RedSub θ → CoRedSub φ → (V : Ψ ⊢ᵛ X ∣ Ξ) → Redᵛ X (sub-val θ φ V)
Fundamental-tm  : {Γ Δ Ψ Ξ : Ctx} {X : Ty} (θ : Γ ⊢ Ψ ∣ Δ) (φ : Γ ∣ Ξ ⊢ Δ)
                → RedSub θ → CoRedSub φ → (M : Ψ ⊢ᵗ X ∣ Ξ) → ∀ {K : Γ ∣ X ⊢ᵏ Δ} → CoRedᵏ X K → SN (cut X (sub-tm θ φ M) K)
Fundamental-cotm : {Γ Δ Ψ Ξ : Ctx} {X : Ty} (θ : Γ ⊢ Ψ ∣ Δ) (φ : Γ ∣ Ξ ⊢ Δ)
                → RedSub θ → CoRedSub φ → (K : Ψ ∣ X ⊢ᵏ Ξ) → CoRedᵏ X (sub-cotm θ φ K)

Fundamental-cmd θ φ rθ rφ (cut X M K) = Fundamental-tm θ φ rθ rφ M (Fundamental-cotm θ φ rθ rφ K)

Fundamental-val θ φ rθ rφ (var i)    = rθ .red i
Fundamental-val θ φ rθ rφ (lam M)    =
  λ π ρ {W} rw rk →
    Fundamental-tm (sub-ex (sub-wk π ρ θ) W) (cosub-wk π ρ φ) (RedSub-ext (RedSub-wk π ρ rθ) rw) (CoRedSub-wk π ρ rφ) M rk
Fundamental-val θ φ rθ rφ unit       = tt
Fundamental-val θ φ rθ rφ (pair V W) = Fundamental-val θ φ rθ rφ V , Fundamental-val θ φ rθ rφ W
Fundamental-val θ φ rθ rφ (inl V)    = Fundamental-val θ φ rθ rφ V
Fundamental-val θ φ rθ rφ (inr W)    = Fundamental-val θ φ rθ rφ W
Fundamental-val θ φ rθ rφ (cont K)   = Fundamental-cotm θ φ rθ rφ K
Fundamental-val θ φ rθ rφ (param t)  = tt

Fundamental-tm θ φ rθ rφ (ret V) rk = Ortho (Fundamental-val θ φ rθ rφ V) rk
Fundamental-tm θ φ rθ rφ (μ C)   {K} rk =
  sn (λ { μ-step → Fundamental-cmd θ (sub-ex φ K) rθ (CoRedSub-ext rφ rk) C })

Fundamental-cotm θ φ rθ rφ (covar i)   = rφ .cored i
Fundamental-cotm θ φ rθ rφ (app V K)   = Fundamental-val θ φ rθ rφ V , Fundamental-cotm θ φ rθ rφ K
Fundamental-cotm θ φ rθ rφ (fst K)     = Fundamental-cotm θ φ rθ rφ K
Fundamental-cotm θ φ rθ rφ (snd K)     = Fundamental-cotm θ φ rθ rφ K
Fundamental-cotm θ φ rθ rφ (case K L) = Fundamental-cotm θ φ rθ rφ K , Fundamental-cotm θ φ rθ rφ L
Fundamental-cotm θ φ rθ rφ (μ̃ C)       =
  λ π ρ {V} rv →
    Fundamental-cmd (sub-ex (sub-wk π ρ θ) V) (cosub-wk π ρ φ) (RedSub-ext (RedSub-wk π ρ rθ) rv) (CoRedSub-wk π ρ rφ) C
Fundamental-cotm θ φ rθ rφ tp          = tt
Fundamental-cotm θ φ rθ rφ (pass V)    = Fundamental-val θ φ rθ rφ V

Red-var-triv : (X : Ty) {Γ : Ctx} (Δ : Ctx) (i : Γ ∋ X) → Redᵛ X (var {Δ = Δ} i)
Red-var-triv `⊥        Δ i = tt
Red-var-triv `𝟙     Δ i    = tt
Red-var-triv `𝓅       Δ i = tt
Red-var-triv (¬ X)     Δ i = tt
Red-var-triv (X `× Y)  Δ i = tt
Red-var-triv (X `+ Y)  Δ i = tt
Red-var-triv (X `⇒ Y)  Δ i = tt

RedSub-id : {Γ Δ : Ctx} → RedSub (sub-id {Γ} {Δ})
RedSub-id {Γ} {Δ} .red {X} i = Red-var-triv X Δ i

CoRedSub-id : {Γ Δ : Ctx} → CoRedSub (cosub-id {Γ} {Δ})
CoRedSub-id {Γ} {Δ} .cored {X} i = tt

SN-theorem : {Γ Δ : Ctx} (C : Γ ⊢ Δ) → SN C
SN-theorem {Γ} {Δ} M = Fundamental-cmd sub-id cosub-id RedSub-id CoRedSub-id M

--------------------------------------------------------------------------
-- eval

step? : {Γ Δ : Ctx} (C : Γ ⊢ Δ) → Step? C
step? (cut X (μ C) K) = next μ-step

step? (cut X (ret (var i)) (covar j))       = done (λ ())
step? (cut X (ret (var i)) (μ̃ C))           = next μ̃-step
step? (cut `⊥ (ret (var i)) tp)            = done (λ ())
step? (cut (X `× Y) (ret (var i)) (fst K)) = done (λ ())
step? (cut (X `× Y) (ret (var i)) (snd K)) = done (λ ())
step? (cut (X `+ Y) (ret (var i)) (case K L)) = done (λ ())
step? (cut (X `⇒ Y) (ret (var i)) (app V K))  = done (λ ())
step? (cut (¬ X) (ret (var i)) (pass V))      = done (λ ())

step? (cut `𝓅 (ret (param t)) (covar j)) = done (λ ())
step? (cut `𝓅 (ret (param t)) (μ̃ C))     = next μ̃-step

step? (cut `𝟙 (ret unit) (covar j)) = done (λ ())
step? (cut `𝟙 (ret unit) (μ̃ C))     = next μ̃-step

step? (cut (X `× Y) (ret (pair V W)) (covar j)) = done (λ ())
step? (cut (X `× Y) (ret (pair V W)) (fst K))   = next fst-step
step? (cut (X `× Y) (ret (pair V W)) (snd K))   = next snd-step
step? (cut (X `× Y) (ret (pair V W)) (μ̃ C))     = next μ̃-step

step? (cut (X `+ Y) (ret (inl V)) (covar j))  = done (λ ())
step? (cut (X `+ Y) (ret (inl V)) (case K L)) = next inl-step
step? (cut (X `+ Y) (ret (inl V)) (μ̃ C))          = next μ̃-step
step? (cut (X `+ Y) (ret (inr W)) (covar j))  = done (λ ())
step? (cut (X `+ Y) (ret (inr W)) (case K L)) = next inr-step
step? (cut (X `+ Y) (ret (inr W)) (μ̃ C))          = next μ̃-step

step? (cut (X `⇒ Y) (ret (lam M)) (covar j)) = done (λ ())
step? (cut (X `⇒ Y) (ret (lam M)) (app V K)) = next app-step
step? (cut (X `⇒ Y) (ret (lam M)) (μ̃ C))     = next μ̃-step

step? (cut (¬ X) (ret (cont K)) (covar j)) = done (λ ())
step? (cut (¬ X) (ret (cont K)) (pass V))  = next pass-step
step? (cut (¬ X) (ret (cont K)) (μ̃ C))     = next μ̃-step

eval : {Γ Δ : Ctx} (C : Γ ⊢ Δ) → Σ[ C₁ ∈ Γ ⊢ Δ ] (C ↦* C₁) × Normal C₁
eval C = eval-acc step? (SN-theorem C)

--------------------------------------------------------------------------
-- derived reductions

-- ⟨ (let x = N in M)[θ,φ] ∣ K ⟩ ↦* ⟨ N[θ,φ] ∣ μ̃x. ⟨ M[θ↑,φ] ∣ K ⟩ ⟩
lett-red : (θ : Γ ⊢ Ψ ∣ Δ) (φ : Γ ∣ Ξ ⊢ Δ) (N : Ψ ⊢ᵗ X ∣ Ξ) (M : (Ψ ∙ X) ⊢ᵗ Y ∣ Ξ) (K : Γ ∣ Y ⊢ᵏ Δ)
         → cut Y (sub-tm θ φ (lett N M)) K
           ↦* cut X (sub-tm θ φ N) (μ̃ (cut Y (sub-tm (sub-lift θ) (cosub-wk (wk-wk wk-id) wk-id φ) M) (wkᵏ K)))
lett-red θ φ N M K = μ-step ◅ ε

-- ⟨ (V W)[θ,φ] ∣ K ⟩ ↦* ⟨ V[θ,φ] ∣ W[θ,φ] · K ⟩
applyL-red : (θ : Γ ⊢ Ψ ∣ Δ) (φ : Γ ∣ Ξ ⊢ Δ) (V : Ψ ⊢ᵛ (X `⇒ Y) ∣ Ξ) (W : Ψ ⊢ᵛ X ∣ Ξ) (K : Γ ∣ Y ⊢ᵏ Δ)
           → cut Y (sub-tm θ φ (applyL V W)) K ↦* cut (X `⇒ Y) (ret (sub-val θ φ V)) (app (sub-val θ φ W) K)
applyL-red θ φ V W K = μ-step ◅ ε

-- ⟨ (fst V)[θ,φ] ∣ K ⟩ ↦* ⟨ V[θ,φ] ∣ fst K ⟩
projFst-red : (θ : Γ ⊢ Ψ ∣ Δ) (φ : Γ ∣ Ξ ⊢ Δ) (V : Ψ ⊢ᵛ (X `× Y) ∣ Ξ) (K : Γ ∣ X ⊢ᵏ Δ)
            → cut X (sub-tm θ φ (projFst V)) K ↦* cut (X `× Y) (ret (sub-val θ φ V)) (fst K)
projFst-red θ φ V K = μ-step ◅ ε

-- ⟨ (snd V)[θ,φ] ∣ K ⟩ ↦* ⟨ V[θ,φ] ∣ snd K ⟩
projSnd-red : (θ : Γ ⊢ Ψ ∣ Δ) (φ : Γ ∣ Ξ ⊢ Δ) (V : Ψ ⊢ᵛ (X `× Y) ∣ Ξ) (K : Γ ∣ Y ⊢ᵏ Δ)
            → cut Y (sub-tm θ φ (projSnd V)) K ↦* cut (X `× Y) (ret (sub-val θ φ V)) (snd K)
projSnd-red θ φ V K = μ-step ◅ ε

-- ⟨ V ∣ μ̃x. ⟨ M[θ↑,φ] ∣ K ⟩ ⟩ ↦* ⟨ M[(θ,V),φ] ∣ K ⟩
frame-red : (θ : Γ ⊢ Ψ ∣ Δ) (φ : Γ ∣ Ξ ⊢ Δ) (V : Γ ⊢ᵛ X ∣ Δ) (M : (Ψ ∙ X) ⊢ᵗ Y ∣ Ξ) (K : Γ ∣ Y ⊢ᵏ Δ)
          → cut X (ret V) (μ̃ (cut Y (sub-tm (sub-lift θ) (cosub-wk (wk-wk wk-id) wk-id φ) M) (wkᵏ K)))
            ↦* cut Y (sub-tm (sub-ex θ V) φ M) K
frame-red θ φ V M K = μ̃-step ◅ ε

-- ⟨ λx. M[θ↑,φ] ∣ V · K ⟩ ↦* ⟨ M[(θ,V),φ] ∣ K ⟩
lam-red : (θ : Γ ⊢ Ψ ∣ Δ) (φ : Γ ∣ Ξ ⊢ Δ) (M : (Ψ ∙ X) ⊢ᵗ Y ∣ Ξ) (V : Γ ⊢ᵛ X ∣ Δ) (K : Γ ∣ Y ⊢ᵏ Δ)
        → cut (X `⇒ Y) (ret (lam (sub-tm (sub-lift θ) (cosub-wk (wk-wk wk-id) wk-id φ) M))) (app V K)
          ↦* cut Y (sub-tm (sub-ex θ V) φ M) K
lam-red θ φ M V K = app-step ◅ ε

-- ⟨ (catch M N)[θ,φ] ∣ K ⟩ ↦* ⟨ M[(θ,cont (μ̃x. ⟨ N[θ↑,φ] ∣ K ⟩)),φ] ∣ K ⟩
catch-red : (θ : Γ ⊢ Ψ ∣ Δ) (φ : Γ ∣ Ξ ⊢ Δ) (M : (Ψ ∙ ¬ X) ⊢ᵗ Y ∣ Ξ) (N : (Ψ ∙ X) ⊢ᵗ Y ∣ Ξ) (K : Γ ∣ Y ⊢ᵏ Δ)
          → cut Y (sub-tm θ φ (catch M N)) K
            ↦* cut Y (sub-tm (sub-ex θ (cont (μ̃ (cut Y (sub-tm (sub-lift θ) (cosub-wk (wk-wk wk-id) wk-id φ) N) (wkᵏ K))))) φ M) K
catch-red θ φ M N K = μ-step ◅ μ̃-step ◅ ε

-- ⟨ (throw V W)[θ,φ] ∣ K ⟩ ↦* ⟨ V[θ,φ] ∣ pass W[θ,φ] ⟩
throw-red : (θ : Γ ⊢ Ψ ∣ Δ) (φ : Γ ∣ Ξ ⊢ Δ) (V : Ψ ⊢ᵛ ¬ X ∣ Ξ) (W : Ψ ⊢ᵛ X ∣ Ξ) (K : Γ ∣ Y ⊢ᵏ Δ)
          → cut Y (sub-tm θ φ (throw V W)) K ↦* cut (¬ X) (ret (sub-val θ φ V)) (pass (sub-val θ φ W))
throw-red θ φ V W K = μ-step ◅ ε

-- ⟨ (casev V M N)[θ,φ] ∣ K ⟩ ↦* ⟨ V[θ,φ] ∣ case (μ̃x. ⟨ M[θ↑,φ] ∣ K ⟩) (μ̃y. ⟨ N[θ↑,φ] ∣ K ⟩) ⟩
casev-red : (θ : Γ ⊢ Ψ ∣ Δ) (φ : Γ ∣ Ξ ⊢ Δ) (V : Ψ ⊢ᵛ (X `+ Y) ∣ Ξ) (M : (Ψ ∙ X) ⊢ᵗ Z ∣ Ξ) (N : (Ψ ∙ Y) ⊢ᵗ Z ∣ Ξ) (K : Γ ∣ Z ⊢ᵏ Δ)
          → cut Z (sub-tm θ φ (casev V M N)) K
            ↦* cut (X `+ Y) (ret (sub-val θ φ V))
                 (case (μ̃ (cut Z (sub-tm (sub-lift θ) (cosub-wk (wk-wk wk-id) wk-id φ) M) (wkᵏ K)))
                       (μ̃ (cut Z (sub-tm (sub-lift θ) (cosub-wk (wk-wk wk-id) wk-id φ) N) (wkᵏ K))))
casev-red θ φ V M N K = μ-step ◅ ε

--------------------------------------------------------------------------
-- soundness of reduction

↦→≈ : {Γ Δ : Ctx} {C₁ C₂ : Γ ⊢ Δ} → C₁ ↦ C₂ → Γ ⊢ C₁ ≈ C₂ ⊣ Δ
↦→≈ μ-step    = μ-beta _ _
↦→≈ μ̃-step    = μ̃-beta _ _
↦→≈ app-step  = app-beta _ _ _
↦→≈ fst-step  = fst-beta _ _ _
↦→≈ snd-step  = snd-beta _ _ _
↦→≈ inl-step  = inl-beta _ _ _
↦→≈ inr-step  = inr-beta _ _ _
↦→≈ pass-step = pass-beta _ _

↦*→≈ : {Γ Δ : Ctx} {C₁ C₂ : Γ ⊢ Δ} → C₁ ↦* C₂ → Γ ⊢ C₁ ≈ C₂ ⊣ Δ
↦*→≈ ε        = ≈-refl
↦*→≈ (s ◅ ss) = ≈-trans (↦→≈ s) (↦*→≈ ss)
