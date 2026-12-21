\begin{code}
{-# OPTIONS --no-postfix-projections #-}

open import Inception.Param.Theory using (Theory; Model)

module Inception.IncSum.Semantics (𝕋 : Theory) (𝔐 : Model 𝕋) (R : Set) where

import Inception.Inc.Alg as A
open import Inception.IncSum.Syntax 𝕋
open import Inception.Prelude
open import Inception.Rewriting


open import Data.Product using (proj₁; proj₂; _,_; <_,_>; curry; _×_; Σ-syntax; uncurry)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Unit using (⊤; tt)
open import Data.Vec using (Vec; _∷_; [])

open import Function.Base using (const; _∘_; id)

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong; cong₂; cong-app; sym; trans; subst)
open Eq.≡-Reasoning using (step-≡-⟩; step-≡-∣; step-≡-⟨; _∎; step-≡)

--------------------------------------------------------------------------

\end{code}
%<*Helpers>
\begin{code}
open import Inception.Cont.Base
open import Inception.Monad.Base using (Monad)
open import Level using (0ℓ)

K : Set → Set
K = K[ R ]

open Monad (K[_]-Monad {x = 0ℓ} R) using (η; _*)
\end{code}
%</Helpers>
\begin{code}

\end{code}
%<*SemTy>
\begin{code}

⟦_⟧ : Ty → Set
⟦ `𝟙 ⟧ = ⊤
⟦ X `× Y ⟧ = ⟦ X ⟧ × ⟦ Y ⟧
⟦ X `+ Y ⟧ = ⟦ X ⟧ ⊎ ⟦ Y ⟧
⟦ X `⇒ Y ⟧ = ⟦ X ⟧ → K ⟦ Y ⟧
⟦ `ℓ ⟧ = Model.𝒟 𝔐 → R
⟦ `𝓅 ⟧ = Model.𝒟 𝔐

\end{code}
%</SemTy>

%<*SemCtx>
\begin{code}

open Sem ⟦_⟧
open Model 𝔐 using (𝒟)

open import Inception.Param.Sem Ty `𝓅 𝕋 ⟦_⟧ 𝔐 (λ x → x)

\end{code}
%</SemCtx>

\begin{code}

\end{code}
%<*SemTerms>
\begin{code}

recK : {X : Set} → R ^ 𝒟 × 𝒟 → K X
recK {X} = A.Alg[_,_].rec (A.K[ R ]-Alg 𝒟 X)

incK : {X : Set} → (R ^ 𝒟 → K X) × (𝒟 → K X) → K X
incK {X} = A.Alg[_,_].inc (A.K[ R ]-Alg 𝒟 X)

mutual

  ⟦_⟧ᵛ : Γ ⊢ᵛ X → ⟦ Γ ⟧ˣ → ⟦ X ⟧
  ⟦ var i ⟧ᵛ = ⟦ i ⟧ᵐ
  ⟦ lam M ⟧ᵛ = curry ⟦ M ⟧ᶜ
  ⟦ pair V W ⟧ᵛ = < ⟦ V ⟧ᵛ , ⟦ W ⟧ᵛ >
  ⟦ inl V ⟧ᵛ ρ = inj₁ (⟦ V ⟧ᵛ ρ)
  ⟦ inr V ⟧ᵛ ρ = inj₂ (⟦ V ⟧ᵛ ρ)
  ⟦ unit ⟧ᵛ = const tt
  ⟦ param t ⟧ᵛ = ⟦ t ⟧ᵖ

  ⟦_⟧ᶜ : Γ ⊢ᶜ X → ⟦ Γ ⟧ˣ → K ⟦ X ⟧
  ⟦ return W ⟧ᶜ = ⟦ W ⟧ᵛ ； η
  ⟦ pm W M ⟧ᶜ = < idf , ⟦ W ⟧ᵛ > ； assocl ； ⟦ M ⟧ᶜ
  ⟦ case V M N ⟧ᶜ = < idf , ⟦ V ⟧ᵛ > ； distl ； Data.Sum.[ ⟦ M ⟧ᶜ , ⟦ N ⟧ᶜ ]
  ⟦ push M N ⟧ᶜ = < idf , ⟦ M ⟧ᶜ > ； τ ； ⟦ N ⟧ᶜ *
  ⟦ app V W ⟧ᶜ = < ⟦ V ⟧ᵛ , ⟦ W ⟧ᵛ > ； ev
  ⟦ rec V W ⟧ᶜ = < ⟦ V ⟧ᵛ , ⟦ W ⟧ᵛ > ； recK
  ⟦ inc M N ⟧ᶜ = < curry ⟦ M ⟧ᶜ , curry ⟦ N ⟧ᶜ > ； incK
\end{code}

%</SemTerms>
\begin{code}

push-return-sem-eq : (γ : ⟦ Γ ⟧ˣ) → (k : (⟦ X ⟧ → R)) → (W : Γ ⊢ᵛ Z) → (M : (Γ ∙ Z) ⊢ᶜ X) →
      (< idf , ⟦ return W ⟧ᶜ > ； τ ； ⟦ M ⟧ᶜ *) γ k ≡ ⟦ M ⟧ᶜ (γ , ⟦ W ⟧ᵛ γ) k
push-return-sem-eq γ k W M = refl

push-sem-eq : (γ : ⟦ Γ ⟧ˣ) → (k : (⟦ X ⟧ → R)) → (M : Γ ⊢ᶜ Z) → (N : (Γ ∙ Z) ⊢ᶜ X) →
      (< idf , ⟦ M ⟧ᶜ > ； τ ； ⟦ N ⟧ᶜ *) γ k ≡ ⟦ M ⟧ᶜ γ (λ t → ((⟦ N ⟧ᶜ *) ∘ τ)  (γ , η t) k)
push-sem-eq γ k M N = refl

pm-sem-eq : (γ : ⟦ Γ ⟧ˣ) → (k : (⟦ X ⟧ → R)) → (W : Γ ⊢ᵛ (Y `× Z)) → (M : (Γ ∙ Y ∙ Z) ⊢ᶜ X) →
      (< idf , ⟦ W ⟧ᵛ > ； assocl ； ⟦ M ⟧ᶜ) γ k ≡ ⟦ M ⟧ᶜ ((γ , proj₁ (⟦ W ⟧ᵛ γ)) , proj₂ (⟦ W ⟧ᵛ γ)) k
pm-sem-eq γ k W M = refl

app-sem-eq : (γ : ⟦ Γ ⟧ˣ) → (k : (⟦ Y ⟧ → R)) → (V : Γ ⊢ᵛ (X `⇒ Y)) → (W : Γ ⊢ᵛ X) →
      (< ⟦ V ⟧ᵛ , ⟦ W ⟧ᵛ > ； ev) γ k ≡ (⟦ V ⟧ᵛ γ) (⟦ W ⟧ᵛ γ) k
app-sem-eq γ k V W = refl

app-lam-sem-eq : (γ : ⟦ Γ ⟧ˣ) → (k : (⟦ Y ⟧ → R)) → (M : (Γ ∙ X) ⊢ᶜ Y) → (V : Γ ⊢ᵛ X) →
      (< ⟦ lam M ⟧ᵛ , ⟦ V ⟧ᵛ > ； ev) γ k ≡ ⟦ M ⟧ᶜ (γ , (⟦ V ⟧ᵛ γ)) k
app-lam-sem-eq γ k M V = refl

mutual
  evalVal : Γ ⊢ᵛ X → ⟦ Γ ⟧ˣ → ⟦ X ⟧
  evalVal (var i) γ =
    ⟦ i ⟧ᵐ γ
  evalVal (lam M) γ a =
    curry (evalComp M) (γ , a)
  evalVal (pair V W) γ =
    evalVal V γ , evalVal W γ
  evalVal (inl V) γ = inj₁ (evalVal V γ)
  evalVal (inr V) γ = inj₂ (evalVal V γ)
  evalVal unit γ = tt

  evalVal (param t) γ = ⟦ t ⟧ᵖ γ

  evalComp :  Γ ⊢ᶜ X → ⟦ Γ ⟧ˣ × (⟦ X ⟧ → R) → R
  evalComp (return W) (γ , k) =
    let w = evalVal W γ in
      k w
  evalComp (pm W M) (γ , k) =
    let w = evalVal W γ in
      evalComp M (((γ , proj₁ w) , proj₂ w) , k)
  evalComp (push M N) (γ , k) =
    evalComp M (γ , λ a →
      evalComp N ((γ , a) , k))
  evalComp (case V M N) (γ , k) with evalVal V γ
  ... | inj₁ v = evalComp M ((γ , v) , k)
  ... | inj₂ v = evalComp N ((γ , v) , k)
  evalComp (app V W) (γ , k) =
    let w₁ = evalVal V γ in
      let w₂ = evalVal W γ in
        (w₁ w₂) k
  evalComp (rec V W) (γ , k) =
    let v = evalVal V γ in
      let w = evalVal W γ in
        v w
  evalComp (inc M N) (γ , k) =
    evalComp M ((γ , λ p →
      evalComp N ((γ , p) , k)) , k)

-- coherences
mutual

  wk-val-coh : (π : Γ ⊇ Δ) (W : Δ ⊢ᵛ X) → ⟦ wk-val π W ⟧ᵛ ≡ (⟦ π ⟧ʷ ； ⟦ W ⟧ᵛ)
  wk-val-coh π (var i) rewrite wk-mem-coh π i = refl
  wk-val-coh π (lam M) rewrite wk-comp-coh (wk-cong π) M = refl
  wk-val-coh π (pair V W) rewrite wk-val-coh π V | wk-val-coh π W = refl
  wk-val-coh π (inl V) rewrite wk-val-coh π V = refl
  wk-val-coh π (inr V) rewrite wk-val-coh π V = refl
  wk-val-coh π unit = refl
  wk-val-coh π (param t) = funext (wk-p-coh π t)

  wk-comp-coh : (π : Γ ⊇ Δ) (M : Δ ⊢ᶜ X) → ⟦ wk-comp π M ⟧ᶜ ≡ (⟦ π ⟧ʷ ； ⟦ M ⟧ᶜ)
  wk-comp-coh π (return W) rewrite wk-val-coh π W = refl
  wk-comp-coh π (pm W M) rewrite wk-val-coh π W | wk-comp-coh (wk-cong (wk-cong π)) M = refl
  wk-comp-coh π (case V M N) rewrite wk-val-coh π V | wk-comp-coh (wk-cong π) M | wk-comp-coh (wk-cong π) N =
    funext λ γ → sym (distl-nat ⟦ π ⟧ʷ ⟦ M ⟧ᶜ ⟦ N ⟧ᶜ γ (⟦ V ⟧ᵛ (⟦ π ⟧ʷ γ)))
  wk-comp-coh π (push M N) rewrite wk-comp-coh π M | wk-comp-coh (wk-cong π) N = refl
  wk-comp-coh π (app V W) rewrite wk-val-coh π V | wk-val-coh π W = refl
  wk-comp-coh π (rec V W) rewrite wk-val-coh π V | wk-val-coh π W = refl
  wk-comp-coh π (inc M N) rewrite wk-comp-coh (wk-cong π) M | wk-comp-coh (wk-cong π) N = refl

{-# REWRITE wk-val-coh #-}
{-# REWRITE wk-comp-coh #-}

wk-sem-trans : (π : Ψ ⊇ Δ) → (δ : Δ ⊇ Γ) → (γ : ⟦ Ψ ⟧ˣ) → ⟦ δ ⟧ʷ (⟦ π ⟧ʷ γ) ≡ ⟦ wk-trans π δ ⟧ʷ γ
wk-sem-trans wk-ε π γ = refl
wk-sem-trans {Γ = ε} (wk-cong π) δ γ = refl
wk-sem-trans {Γ = Γ ∙ X} (wk-cong {X = X} π) (wk-cong {X = X} δ) γ =
       ⟦ wk-cong {X = X} δ ⟧ʷ (⟦ wk-cong {X = X} π ⟧ʷ γ)
      ≡⟨ refl ⟩
       ⟦ δ ⟧ʷ (⟦ π ⟧ʷ (proj₁ γ )) , proj₂ γ
      ≡⟨ cong (λ y → y , proj₂ γ) (wk-sem-trans π δ (proj₁ γ)) ⟩
       ⟦ wk-trans π δ ⟧ʷ (proj₁ γ) , proj₂ γ
      ≡⟨ refl ⟩
       ⟦ wk-cong {X = X} (wk-trans π δ) ⟧ʷ γ ∎
wk-sem-trans {Γ = Γ ∙ Y} (wk-cong {X = X} π) (wk-wk {X = X} δ) γ =
       ⟦ wk-wk {X = X} δ ⟧ʷ (⟦ wk-cong {X = X} π ⟧ʷ γ)
      ≡⟨ refl ⟩
       ⟦ δ ⟧ʷ (⟦ π ⟧ʷ (proj₁ γ))
      ≡⟨ wk-sem-trans π δ (proj₁ γ) ⟩
       ⟦ wk-trans π δ ⟧ʷ (proj₁ γ)
      ≡⟨ refl ⟩
       ⟦ wk-trans (wk-cong {X = X} π) (wk-wk {X = X} δ) ⟧ʷ γ ∎
wk-sem-trans (wk-wk π) wk-ε γ = refl
wk-sem-trans (wk-wk {X = X} π) (wk-cong {X = Y} δ) γ =
       ⟦ wk-cong {X = Y} δ ⟧ʷ (⟦ wk-wk {X = X} π ⟧ʷ γ)
      ≡⟨ refl ⟩
       ⟦ δ ⟧ʷ (proj₁ (⟦ π ⟧ʷ (proj₁ γ))) , proj₂ (⟦ π ⟧ʷ (proj₁ γ))
      ≡⟨ wk-sem-trans π (wk-cong δ) (proj₁ γ) ⟩
       ⟦ wk-trans π (wk-cong δ) ⟧ʷ (proj₁ γ)
      ≡⟨ refl ⟩
       ⟦ wk-wk {X = X} (wk-trans π (wk-cong δ)) ⟧ʷ γ ∎
wk-sem-trans (wk-wk π) (wk-wk δ) γ = wk-sem-trans π (wk-wk δ) (proj₁ γ)

⟦_⟧ˢ : Γ ⊢ Δ → ⟦ Γ ⟧ˣ → ⟦ Δ ⟧ˣ
⟦ sub-ε ⟧ˢ = const tt
⟦ sub-ex θ V ⟧ˢ = < ⟦ θ ⟧ˢ , ⟦ V ⟧ᵛ >

sub-mem-coh : (θ : Γ ⊢ Δ) (i : Δ ∋ X) → ⟦ sub-mem θ i ⟧ᵛ ≡ (⟦ θ ⟧ˢ ； ⟦ i ⟧ᵐ)
sub-mem-coh (sub-ex θ V) here = refl
sub-mem-coh (sub-ex θ V) (there i) rewrite sub-mem-coh θ i = refl
{-# REWRITE sub-mem-coh #-}

sub-wk-coh : (π : Γ ⊇ Δ) (θ : Δ ⊢ Ψ) → ⟦ sub-wk π θ ⟧ˢ ≡ (⟦ π ⟧ʷ ； ⟦ θ ⟧ˢ)
sub-wk-coh π sub-ε = refl
sub-wk-coh π (sub-ex θ V) rewrite sub-wk-coh π θ = refl
{-# REWRITE sub-wk-coh #-}

sub-id-coh : ⟦ sub-id {Γ} ⟧ˢ ≡ id
sub-id-coh {ε} = refl
sub-id-coh {Γ ∙ X} = funext λ { (γ , a) → cong₂ _,_ (happly (sub-id-coh {Γ}) γ) refl }
{-# REWRITE sub-id-coh #-}

toP-coh : (V : Γ ⊢ᵛ `𝓅) → ⟦ toP V ⟧ᵖ ≡ ⟦ V ⟧ᵛ
toP-coh (var i) = refl
toP-coh (param t) = refl

mutual
  sub-val-coh : (θ : Γ ⊢ Δ) (V : Δ ⊢ᵛ X) → ⟦ sub-val θ V ⟧ᵛ ≡ (⟦ θ ⟧ˢ ； ⟦ V ⟧ᵛ)
  sub-val-coh θ (var i) = refl
  sub-val-coh θ (lam M) rewrite sub-comp-coh (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) M = refl
  sub-val-coh θ (pair V W) rewrite sub-val-coh θ V | sub-val-coh θ W = refl
  sub-val-coh θ (inl V) rewrite sub-val-coh θ V = refl
  sub-val-coh θ (inr V) rewrite sub-val-coh θ V = refl
  sub-val-coh θ unit = refl
  sub-val-coh θ (param t) = funext (sub-p-coh toP θ ⟦ θ ⟧ˢ (λ i γ → happly (toP-coh (sub-mem θ i)) γ) t)

  sub-comp-coh : (θ : Γ ⊢ Δ) (M : Δ ⊢ᶜ X) → ⟦ sub-comp θ M ⟧ᶜ ≡ (⟦ θ ⟧ˢ ； ⟦ M ⟧ᶜ)
  sub-comp-coh θ (return V) rewrite sub-val-coh θ V = refl
  sub-comp-coh θ (pm V M) rewrite sub-val-coh θ V | sub-comp-coh (sub-ex (sub-ex (sub-wk (wk-wk (wk-wk wk-id)) θ) (var (there here))) (var here)) M = refl
  sub-comp-coh θ (case V M N) rewrite sub-val-coh θ V | sub-comp-coh (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) M | sub-comp-coh (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) N =
    funext λ γ → sym (distl-nat ⟦ θ ⟧ˢ ⟦ M ⟧ᶜ ⟦ N ⟧ᶜ γ (⟦ V ⟧ᵛ (⟦ θ ⟧ˢ γ)))
  sub-comp-coh θ (push M N) rewrite sub-comp-coh θ M | sub-comp-coh (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) N = refl
  sub-comp-coh θ (app V W) rewrite sub-val-coh θ V | sub-val-coh θ W = refl
  sub-comp-coh θ (rec V W) rewrite sub-val-coh θ V | sub-val-coh θ W = refl
  sub-comp-coh θ (inc M N) rewrite sub-comp-coh (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) M | sub-comp-coh (sub-ex (sub-wk (wk-wk wk-id) θ) (var here)) N = refl

{-# REWRITE sub-val-coh #-}
{-# REWRITE sub-comp-coh #-}

--------------------------------------------------------------------------
-- soundness

mutual
  eqVal : Γ ⊢ᵛ V ≈ W ∶ X → ⟦ V ⟧ᵛ ≡ ⟦ W ⟧ᵛ
  eqVal ≈-refl = refl
  eqVal (≈-sym p) = sym (eqVal p)
  eqVal (≈-trans p q) = trans (eqVal p) (eqVal q)
  eqVal (lam-cong p) = cong curry (eqComp p)
  eqVal (pair-cong p q) = cong₂ <_,_> (eqVal p) (eqVal q)
  eqVal (inl-cong p) rewrite eqVal p = refl
  eqVal (inr-cong p) rewrite eqVal p = refl
  eqVal (param-cong p) = funext (≈ᵖ-sound p)
  eqVal (param-var i) = refl
  eqVal (unit-eta _) = refl
  eqVal (lam-eta _) = refl

  eqComp : Γ ⊢ᶜ M ≈ N ∶ X → ⟦ M ⟧ᶜ ≡ ⟦ N ⟧ᶜ
  eqComp ≈-refl = refl
  eqComp (≈-sym p) = sym (eqComp p)
  eqComp (≈-trans p q) = trans (eqComp p) (eqComp q)
  eqComp (return-cong p) rewrite eqVal p = refl
  eqComp (pm-cong p q) rewrite eqVal p | eqComp q = refl
  eqComp (case-cong p q r) rewrite eqVal p | eqComp q | eqComp r = refl
  eqComp (push-cong p q) rewrite eqComp p | eqComp q = refl
  eqComp (app-cong p q) rewrite eqVal p | eqVal q = refl
  eqComp (rec-cong p q) rewrite eqVal p | eqVal q = refl
  eqComp (inc-cong p q) rewrite eqComp p | eqComp q = refl
  eqComp (pm-beta _ _ _) = refl
  eqComp (pm-eta V M) = refl
  eqComp (return-beta V M) = refl
  eqComp (return-eta _) = refl
  eqComp (push-eta M N P) = refl
  eqComp (lam-beta M V) = refl
  eqComp (case-inl-beta V M N) = refl
  eqComp (case-inr-beta V M N) = refl
  eqComp (case-eta V M) = funext λ γ → distl-η ⟦ M ⟧ᶜ γ (⟦ V ⟧ᵛ γ)
  eqComp (inc-weak _ N) = refl
  eqComp (inc-subst _ _) = refl
  eqComp (inc-ext M V) = refl
  eqComp (inc-assoc M N P) = refl
  eqComp (rec-push V W M) = refl
  eqComp (inc-push M N P) = refl

module TopLevel {ℛ : Ty} {k₀ : ⟦ ℛ ⟧ → R} where

  open import Inception.IncSum.GCMachine 𝕋 ℛ as GCM renaming (_→ᶜ_ to _→ᴳ_)
  open import Inception.IncSum.Machine 𝕋 ℛ as M renaming (_→ᶜ_ to _→ᴹ_; _→ᶜ*_ to _→ᴹ*_)

  open import Inception.IncSum.GCTranslation 𝕋 ℛ

\end{code}
%<*SemMEnv>
\begin{code}
  mutual
    ⟦_⟧ᴱ : M.MEnv Γ → ⟦ Γ ⟧ˣ
    ⟦ ⋄ ⟧ᴱ = tt
    ⟦ γ · 𝐖 ⟧ᴱ = ⟦ γ ⟧ᴱ , ⟦ 𝐖 ⟧ⱽ

    ⟦_⟧ⱽ : (𝐖 : MVal X) → ⟦ X ⟧
    ⟦ unitᵛ ⟧ⱽ = tt
    ⟦ pairᵛ 𝐕 𝐖 ⟧ⱽ = ⟦ 𝐕 ⟧ⱽ , ⟦ 𝐖 ⟧ⱽ
    ⟦ inlᵛ 𝐕 ⟧ⱽ = inj₁ ⟦ 𝐕 ⟧ⱽ
    ⟦ inrᵛ 𝐕 ⟧ⱽ = inj₂ ⟦ 𝐕 ⟧ⱽ
    ⟦ cloᵛ M γ ⟧ⱽ = (curry ⟦ M ⟧ᶜ) ⟦ γ ⟧ᴱ
    ⟦ paramᵛ c ⟧ⱽ = ⟦ c ⟧ᵖ tt
    ⟦ jumpᵛ M γ K ⟧ⱽ = λ x → ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , x) ⟦ K ⟧ᴷ

    ⟦_⟧ᶜˢ : M.CStack X → K ⟦ X ⟧ → K ⟦ ℛ ⟧
    ⟦ ◻ ⟧ᶜˢ = idf
    ⟦ < M ； γ >∷ K ⟧ᶜˢ = < const ⟦ γ ⟧ᴱ , idf > ； τ ； (⟦ M ⟧ᶜ *) ； ⟦ K ⟧ᶜˢ

    ⟦_⟧ᴷ : M.CStack X → ⟦ X ⟧ → R
    ⟦_⟧ᴷ K t = ⟦ K ⟧ᶜˢ (η t) k₀
\end{code}
%</SemM.MEnv>

%<*SemCState>
\begin{code}
  ⟦_⟧ᶜꟴ : M.CState → R
  ⟦ ⟨ 𝐖 ╎ K ⟩ ⟧ᶜꟴ = (η ⟦ 𝐖 ⟧ⱽ) ⟦ K ⟧ᴷ
  ⟦ ⟨ M ╎ γ ╎ K ⟩ ⟧ᶜꟴ = ⟦ M ⟧ᶜ ⟦ γ ⟧ᴱ ⟦ K ⟧ᴷ
\end{code}
%</SemM.CState>

\begin{code}

  lookup-eq : (i : Γ ∋ X) → (γ : M.MEnv Γ) → ⟦ i ⟧ᵐ ⟦ γ ⟧ᴱ ≡ ⟦ M.lookup i γ ⟧ⱽ
  lookup-eq here (γ · 𝐖) = refl
  lookup-eq (there i) (γ · 𝐖) = lookup-eq i γ

  param-mem-correct : (γ : M.MEnv Γ) → (i : Γ ∋ `𝓅) → (e : ⟦ ε ⟧ˣ) → ⟦ M.unparam (sub-mem (M.menv-sub γ) i) ⟧ᵖ e ≡ ⟦ i ⟧ᵐ ⟦ γ ⟧ᴱ
  param-mem-correct (γ · 𝐖) (there i) e = param-mem-correct γ i e
  param-mem-correct (γ · paramᵛ c) here e = refl

  param-correct : (γ : M.MEnv Γ) → (t : Γ ⊢ᵖ) → ⟦ t ⟧ᵖ ⟦ γ ⟧ᴱ ≡ ⟦ sub-p M.unparam (M.menv-sub γ) t ⟧ᵖ tt
  param-correct γ t = sym (sub-p-coh M.unparam (M.menv-sub γ) (λ _ → ⟦ γ ⟧ᴱ) (param-mem-correct γ) t tt)

  eval-correct : (W : Γ ⊢ᵛ X) → (γ : M.MEnv Γ) → ⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ ≡ ⟦ M.eval W γ ⟧ⱽ
  eval-correct (var i) γ = lookup-eq i γ
  eval-correct (lam M) γ = refl
  eval-correct (pair V W) γ = cong₂ _,_ (eval-correct V γ) (eval-correct W γ)
  eval-correct (inl V) γ = cong inj₁ (eval-correct V γ)
  eval-correct (inr V) γ = cong inj₂ (eval-correct V γ)
  eval-correct unit γ = refl
  eval-correct (param t) γ = param-correct γ t

  push-eq : (K : M.CStack X) → (KX : K[ R ] ⟦ X ⟧) → ⟦ K ⟧ᶜˢ (λ k → KX k) k₀ ≡ KX (λ y → ⟦ K ⟧ᶜˢ (λ k → k y) k₀)
  push-eq ◻ KX = refl
  push-eq {X = X} ((< M ； γ >∷ K)) KX =           ⟦ < M ； γ >∷ K ⟧ᶜˢ KX k₀
                                    ≡⟨ refl ⟩
                                      ⟦ K ⟧ᶜˢ (λ k → (λ x → KX (λ z → ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , z) x)) k) k₀
                                    ≡⟨ push-eq K (λ x → KX (λ z → ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , z) x)) ⟩
                                      (λ x → KX (λ z → ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , z) x)) (λ y → ⟦ K ⟧ᶜˢ (λ k → k y) k₀)
                                    ≡⟨ refl ⟩
                                      KX (λ z →       ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , z) (λ y → ⟦ K ⟧ᶜˢ (λ k → k y) k₀)            )
                                    ≡⟨ cong KX push-eq-fun ⟩
                                      KX (λ z →       ⟦ K ⟧ᶜˢ (λ k → ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , z) k) k₀                      )
                                    ≡⟨ refl ⟩
                                      KX (λ y → ⟦ < M ； γ >∷ K ⟧ᶜˢ (λ k → k y) k₀) ∎

                                    where
                                      push-eq-at : (z : ⟦ X ⟧) → ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , z) (λ y → ⟦ K ⟧ᶜˢ (λ k → k y) k₀) ≡ ⟦ K ⟧ᶜˢ (λ k → ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , z) k) k₀
                                      push-eq-at z = sym (push-eq K (⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , z)))

                                      push-eq-fun : (λ z → ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , z) (λ y → ⟦ K ⟧ᶜˢ (λ k → k y) k₀)) ≡ (λ z → ⟦ K ⟧ᶜˢ (λ k → ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , z) k) k₀)
                                      push-eq-fun = funext push-eq-at

  jump-eq : (𝐖 : MVal `ℓ) → (𝐕 : MVal `𝓅) → ⟦ 𝐖 ⟧ⱽ ⟦ 𝐕 ⟧ⱽ ≡ ⟦ jump-to-state 𝐖 𝐕 ⟧ᶜꟴ
  jump-eq (jumpᵛ _ _ _) 𝐕 = refl

  eval-jump-eq : (W : Γ ⊢ᵛ `ℓ) → (V : Γ ⊢ᵛ `𝓅) → (γ : M.MEnv Γ) → ⟦ M.eval W γ ⟧ⱽ ⟦ M.eval V γ ⟧ⱽ ≡ ⟦ jump-to-state (M.eval W γ) (M.eval V γ) ⟧ᶜꟴ
  eval-jump-eq W V γ = jump-eq (M.eval W γ) (M.eval V γ)

  clo-eq : (𝐖 : MVal (X `⇒ Y)) → (w : ⟦ X ⟧) → (γ : ⟦ proj₁ (clo-to-comp 𝐖) ⟧ˣ) → (eq : γ ≡ ⟦ proj₂ (proj₂ (clo-to-comp 𝐖)) ⟧ᴱ) → ⟦ 𝐖 ⟧ⱽ w ≡ ⟦ proj₁ (proj₂ (clo-to-comp 𝐖)) ⟧ᶜ (γ , w)
  clo-eq (cloᵛ M _) w γ eq = cong (λ x → curry ⟦ M ⟧ᶜ x w) (sym eq)

  proj₁-val-eq : (𝐖 : MVal (X `× Y)) → proj₁ ⟦ 𝐖 ⟧ⱽ ≡ ⟦ M.proj₁-val 𝐖 ⟧ⱽ
  proj₁-val-eq (pairᵛ 𝐕 𝐖) = refl

  proj₂-val-eq : (𝐖 : MVal (X `× Y)) → proj₂ ⟦ 𝐖 ⟧ⱽ ≡ ⟦ M.proj₂-val 𝐖 ⟧ⱽ
  proj₂-val-eq (pairᵛ 𝐕 𝐖) = refl

  eval-proj₁-eq : (W : Γ ⊢ᵛ (X `× Y)) → (γ : M.MEnv Γ) → (proj₁ (⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ)) ≡ ⟦ M.proj₁-val (M.eval W γ) ⟧ⱽ
  eval-proj₁-eq W γ = trans (cong proj₁ (eval-correct W γ)) (proj₁-val-eq (M.eval W γ))

  eval-proj₂-eq : (W : Γ ⊢ᵛ (X `× Y)) → (γ : M.MEnv Γ) → (proj₂ (⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ)) ≡ ⟦ M.proj₂-val (M.eval W γ) ⟧ⱽ
  eval-proj₂-eq W γ = trans (cong proj₂ (eval-correct W γ)) (proj₂-val-eq (M.eval W γ))

  eval-case₀-eq : (𝐕 : M.MVal (X `+ Y)) → (M : (Γ ∙ X) ⊢ᶜ Z) → (N : (Γ ∙ Y) ⊢ᶜ Z) → (γ : M.MEnv Γ) → (L : M.CStack Z) → (Data.Sum.[_,_] {C = λ _ → K ⟦ Z ⟧} ⟦ M ⟧ᶜ ⟦ N ⟧ᶜ) (distl (⟦ γ ⟧ᴱ , ⟦ 𝐕 ⟧ⱽ)) ⟦ L ⟧ᴷ ≡ ⟦ M.eval-case₀ 𝐕 M N γ L ⟧ᶜꟴ
  eval-case₀-eq (inlᵛ 𝐕) M N γ L = refl
  eval-case₀-eq (inrᵛ 𝐕) M N γ L = refl

  compstate-eq : {σ σ₁ : M.CState} → σ →ᴹ σ₁ → ⟦ σ ⟧ᶜꟴ ≡ ⟦ σ₁ ⟧ᶜꟴ
  compstate-eq (eval→ {W = W} {γ = γ} {K = K}) =
    η (⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ) ⟦ K ⟧ᴷ ≡⟨ cong (λ x → η x ⟦ K ⟧ᴷ) eq ⟩ η ⟦ M.eval W γ ⟧ⱽ ⟦ K ⟧ᴷ ∎
    where
      eq = eval-correct W γ
  compstate-eq (return→ {𝐖 = 𝐖} {M = M} {γ = γ} {K = K}) =
      η ⟦ 𝐖 ⟧ⱽ ⟦ < M ； γ >∷ K ⟧ᴷ
    ≡⟨ refl ⟩
     ⟦ K ⟧ᶜˢ (λ k₁ → ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , ⟦ 𝐖 ⟧ⱽ) k₁) k₀
    ≡⟨ eq ⟩
     ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , ⟦ 𝐖 ⟧ⱽ) (λ y → ⟦ K ⟧ᶜˢ (λ k₁ → k₁ y) k₀)
    ≡⟨ refl ⟩
     ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , ⟦ 𝐖 ⟧ⱽ) ⟦ K ⟧ᴷ ∎
    where
      eq = push-eq K (⟦ M ⟧ᶜ (⟦ γ ⟧ᴱ , ⟦ 𝐖 ⟧ⱽ))
  compstate-eq (push→ {M = M} {N = N} {γ = γ} {K = K}) =
    (< idf , ⟦ M ⟧ᶜ > ； τ ； ⟦ N ⟧ᶜ *) ⟦ γ ⟧ᴱ ⟦ K ⟧ᴷ
     ≡⟨ refl ⟩
     ⟦ M ⟧ᶜ ⟦ γ ⟧ᴱ (λ z → ⟦ N ⟧ᶜ (⟦ γ ⟧ᴱ , z) (λ y → ⟦ K ⟧ᶜˢ (λ k₁ → k₁ y) k₀))
     ≡⟨ cong (⟦ M ⟧ᶜ ⟦ γ ⟧ᴱ) (funext (λ x → sym (push-eq K (⟦ N ⟧ᶜ (⟦ γ ⟧ᴱ , x))))) ⟩
     ⟦ M ⟧ᶜ ⟦ γ ⟧ᴱ (λ y → ⟦ K ⟧ᶜˢ (λ k₁ → ⟦ N ⟧ᶜ (⟦ γ ⟧ᴱ , y) k₁) k₀)
     ≡⟨ refl ⟩
     ⟦ M ⟧ᶜ ⟦ γ ⟧ᴱ ⟦ < N ； γ >∷ K ⟧ᴷ ∎
  compstate-eq (inc→) = refl
  compstate-eq (rec→ {V = V} {W = W} {γ = γ} {K = K}) =
    (< ⟦ V ⟧ᵛ , ⟦ W ⟧ᵛ > ； recK) ⟦ γ ⟧ᴱ ⟦ K ⟧ᴷ ≡⟨ refl ⟩ ⟦ V ⟧ᵛ ⟦ γ ⟧ᴱ (⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ) ≡⟨ cong₂ (λ x y → x y) eq₁ eq₂ ⟩ ⟦ M.eval V γ ⟧ⱽ ⟦ M.eval W γ ⟧ⱽ ≡⟨ eval-jump-eq V W γ ⟩ ⟦ M.eval-jump V W γ ⟧ᶜꟴ ∎
    where
      eq₁ = eval-correct V γ
      eq₂ = eval-correct W γ
  compstate-eq (case→ {Z = Z} {V = V} {γ = γ} {M = M} {N = N} {K = K₁}) =
    (< idf , ⟦ V ⟧ᵛ > ； distl ； Data.Sum.[ ⟦ M ⟧ᶜ , ⟦ N ⟧ᶜ ]) ⟦ γ ⟧ᴱ ⟦ K₁ ⟧ᴷ
      ≡⟨ refl ⟩
    (Data.Sum.[_,_] {C = λ _ → K ⟦ Z ⟧} ⟦ M ⟧ᶜ ⟦ N ⟧ᶜ) (distl (⟦ γ ⟧ᴱ , ⟦ V ⟧ᵛ ⟦ γ ⟧ᴱ)) (λ t → ⟦ K₁ ⟧ᶜˢ (λ k → k t) k₀)
      ≡⟨ cong (λ x → (Data.Sum.[_,_] {C = λ _ → K ⟦ Z ⟧} ⟦ M ⟧ᶜ ⟦ N ⟧ᶜ) (distl (⟦ γ ⟧ᴱ , x)) (λ t → ⟦ K₁ ⟧ᶜˢ (λ k → k t) k₀)) (eval-correct V γ) ⟩
    (Data.Sum.[_,_] {C = λ _ → K ⟦ Z ⟧} ⟦ M ⟧ᶜ ⟦ N ⟧ᶜ) (distl (⟦ γ ⟧ᴱ , ⟦ M.eval V γ ⟧ⱽ)) ⟦ K₁ ⟧ᴷ
      ≡⟨ eval-case₀-eq (M.eval V γ) M N γ K₁ ⟩
    ⟦ M.eval-case₀ (M.eval V γ) M N γ K₁ ⟧ᶜꟴ
      ≡⟨ refl ⟩
    ⟦ M.eval-case V M N γ K₁ ⟧ᶜꟴ ∎
  compstate-eq (pmᶜ→ {W = W} {γ = γ} {M = M} {K = K}) =
    (< idf , ⟦ W ⟧ᵛ > ； assocl ； ⟦ M ⟧ᶜ) ⟦ γ ⟧ᴱ ⟦ K ⟧ᴷ
    ≡⟨ refl ⟩
      ⟦ M ⟧ᶜ (assocl ( ⟦ γ ⟧ᴱ , ⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ )) ⟦ K ⟧ᴷ
    ≡⟨ cong (λ x → ⟦ M ⟧ᶜ (assocl ( ⟦ γ ⟧ᴱ , x )) ⟦ K ⟧ᴷ) (cong₂ _,_ (eval-proj₁-eq W γ) (eval-proj₂-eq W γ)) ⟩
     ⟦ M ⟧ᶜ ((⟦ γ ⟧ᴱ , ⟦ M.proj₁-val (M.eval W γ) ⟧ⱽ) , ⟦ M.proj₂-val (M.eval W γ) ⟧ⱽ) ⟦ K ⟧ᴷ ∎
  compstate-eq (app→ {V = V} {W = W} {γ = γ} {K = K}) =
    cong (λ x → x (λ y → ⟦ K ⟧ᶜˢ (λ k → k y) k₀))
      (⟦ V ⟧ᵛ ⟦ γ ⟧ᴱ (⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ)
      ≡⟨ cong (λ x → x (⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ)) (eval-correct V γ) ⟩
      ⟦ M.eval V γ ⟧ⱽ (⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ)
      ≡⟨ clo-eq (M.eval V γ) (⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ) ⟦ proj₂ (proj₂ (clo-to-comp (M.eval V γ))) ⟧ᴱ refl ⟩
      ⟦ proj₁ (proj₂ (clo-to-comp (M.eval V γ))) ⟧ᶜ (⟦ proj₂ (proj₂ (clo-to-comp (M.eval V γ))) ⟧ᴱ , (⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ))
      ≡⟨ refl ⟩
      curry ⟦ proj₁ (proj₂ (clo-to-comp (M.eval V γ))) ⟧ᶜ ⟦ proj₂ (proj₂ (clo-to-comp (M.eval V γ))) ⟧ᴱ (⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ)
      ≡⟨ cong (λ x → curry ⟦ proj₁ (proj₂ (clo-to-comp (M.eval V γ))) ⟧ᶜ ⟦ proj₂ (proj₂ (clo-to-comp (M.eval V γ))) ⟧ᴱ x) (eval-correct W γ) ⟩
      curry ⟦ proj₁ (proj₂ (clo-to-comp (M.eval V γ))) ⟧ᶜ ⟦ proj₂ (proj₂ (clo-to-comp (M.eval V γ))) ⟧ᴱ ⟦ M.eval W γ ⟧ⱽ
      ≡⟨ cong (λ x → curry ⟦ proj₁ (proj₂ (clo-to-comp (M.eval V γ))) ⟧ᶜ x ⟦ M.eval W γ ⟧ⱽ) refl ⟩
      ⟦ proj₁ (proj₂ (clo-to-comp (M.eval V γ))) ⟧ᶜ (⟦ proj₂ (proj₂ (clo-to-comp (M.eval V γ))) ⟧ᴱ , ⟦ M.eval W γ ⟧ⱽ) ∎ )

  compstate-eq* : {σ σ₁ : M.CState} → σ →ᴹ* σ₁ → ⟦ σ ⟧ᶜꟴ ≡ ⟦ σ₁ ⟧ᶜꟴ
  compstate-eq* ε = refl
  compstate-eq* (s ◅ ss) = trans (compstate-eq s) (compstate-eq* ss)

  comp-machine-transitions-correct : (M : ε ⊢ᶜ ℛ) → ⟦ ⟨ M ╎ ⋄ ╎ ◻ ⟩ ⟧ᶜꟴ ≡ ⟦ proj₁ (exec M) ⟧ᶜꟴ
  comp-machine-transitions-correct M = compstate-eq* (proj₁ (proj₂ (proj₂ (proj₂ (exec M)))))

\end{code}
%<*SubVarCorrect>
\begin{code}
  comp-machine-correct : (M : ε ⊢ᶜ ℛ) → ⟦ M ⟧ᶜ tt k₀ ≡ k₀ ⟦ (proj₁ (proj₂ (exec M))) ⟧ⱽ
\end{code}
%</SubVarCorrect>
\begin{code}

  comp-machine-correct M =
      ⟦ M ⟧ᶜ tt k₀
    ≡⟨ eq ⟩
      ⟦ proj₁ (exec M) ⟧ᶜꟴ
    ≡⟨ cong ⟦_⟧ᶜꟴ hs ⟩
      ⟦ ⟨ proj₁ (M.halting-state (proj₁ (exec M)) (proj₁ (proj₂ (proj₂ (exec M))))) ╎ ◻ ⟩ ⟧ᶜꟴ
    ≡⟨ refl ⟩
      k₀ ⟦ proj₁ (M.halting-state (proj₁ (exec M)) (proj₁ (proj₂ (proj₂ (exec M))))) ⟧ⱽ
    ≡⟨ cong (λ x → k₀ ⟦ x ⟧ⱽ) (sym (proj₂ (proj₂ (proj₂ (proj₂ (exec M)))))) ⟩
      k₀ ⟦ proj₁ (proj₂ (exec M)) ⟧ⱽ ∎
    where
      eq = comp-machine-transitions-correct M
      hs = proj₂ (M.halting-state (proj₁ (exec M)) (proj₁ (proj₂ (proj₂ (exec M)))))

\end{code}

\begin{code}
  mutual
    ⟦_⟧ᴱᴳ : GCM.MEnv Γ → ⟦ Γ ⟧ˣ
    ⟦ ⋄ ⟧ᴱᴳ = tt
    ⟦ γ · 𝐖 ⟧ᴱᴳ = ⟦ γ ⟧ᴱᴳ , (⟦ 𝐖 ⟧ᵛ ⟦ γ ⟧ᴱᴳ)
    ⟦ γ ·﹝ M ╎ p ╎ K ﹞ ⟧ᴱᴳ =
      let
        a = ⟦ M ⟧ᶜ
      in
      ⟦ γ ⟧ᴱᴳ , λ x → ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱᴳ , x) (⟦ K ⟧ᴷᴳ (⟦ p ⟧ʷˣ ⟦ γ ⟧ᴱᴳ))

    ⟦_⟧ᶜˢᴳ : GCM.CStack Γ X → ⟦ Γ ⟧ˣ → K ⟦ X ⟧ → K ⟦ ℛ ⟧
    ⟦ ◻ ⟧ᶜˢᴳ tt = idf
    ⟦ < M ； p >∷ K ⟧ᶜˢᴳ e = < const e , idf > ； τ ； (⟦ M ⟧ᶜ *) ； ⟦ K ⟧ᶜˢᴳ (⟦ p ⟧ʷˣ e)

    ⟦_⟧ᴷᴳ : GCM.CStack Γ X → ⟦ Γ ⟧ˣ → ⟦ X ⟧ → R
    ⟦_⟧ᴷᴳ K e t = (⟦ K ⟧ᶜˢᴳ e) (η t) k₀

  ⟦_⟧ᶜꟴᴳ : GCM.CState → R
  ⟦ ⟨ γ ； 𝐖 ╎ p ╎ K ⟩ ⟧ᶜꟴᴳ = (η (⟦ 𝐖 ⟧ᵛ ⟦ γ ⟧ᴱᴳ)) (⟦ K ⟧ᴷᴳ (⟦ p ⟧ʷˣ ⟦ γ ⟧ᴱᴳ))
  ⟦ ⟨ γ ╎ M ╎ p ╎ K ⟩ ⟧ᶜꟴᴳ = ⟦ M ⟧ᶜ ⟦ γ ⟧ᴱᴳ (⟦ K ⟧ᴷᴳ (⟦ p ⟧ʷˣ ⟦ γ ⟧ᴱᴳ))

  initial-states-agree : (M : ε ⊢ᶜ ℛ) → ⟦ GCM.⟨ GCM.⋄ ╎ M ╎ wkext-id ╎ GCM.◻ ⟩ ⟧ᶜꟴᴳ ≡ ⟦ gcmcstate-to-mcstate GCM.⟨ GCM.⋄ ╎ M ╎ wkext-id ╎ GCM.◻ ⟩ ⟧ᶜꟴ
  initial-states-agree M = refl

  open Reduction _→ᴹ_ renaming (_~>*_ to _→ᴹ*_; Normal to Normalᴹ; Step? to Step?ᴹ)
  open Reduction _→ᴳ_ renaming (_~>*_ to _→ᴳ*_; Normal to Normalᴳ; Step? to Step?ᴳ)
  open Inception.Param.Theory.Interp (Model.interp 𝔐)

  mutual
    vecs-agree : {Γ : Ctx} → (γ : GCM.MEnv Γ) → {n : ℕ} → (v : Vec (Param Γ) n) → ⟦ v ⟧ᵖˢ ⟦ γ ⟧ᴱᴳ ≡ ⟦ close-vec γ v ⟧ᵖˢ tt
    vecs-agree γ [] = refl
    vecs-agree γ (t ∷ v) = cong₂ _∷_ (params-agree γ t) (vecs-agree γ v)

    params-agree : {Γ : Ctx} → (γ : GCM.MEnv Γ) → (t : Param Γ) → ⟦ t ⟧ᵖ ⟦ γ ⟧ᴱᴳ ≡ ⟦ close-param γ t ⟧ᵖ tt
    params-agree ⋄ (pop o x) = refl
    params-agree (γ · V) (pvar (there i)) = params-agree γ (pvar i)
    params-agree (γ · V) (pop o v) =
                ⟦ Param.pop o v ⟧ᵖ (⟦ γ ⟧ᴱᴳ , ⟦ V ⟧ᵛ ⟦ γ ⟧ᴱᴳ)
      ≡⟨ refl ⟩ ⟦ o ⟧ᵒ (⟦ v ⟧ᵖˢ (⟦ γ ⟧ᴱᴳ , ⟦ V ⟧ᵛ ⟦ γ ⟧ᴱᴳ))
      ≡⟨ cong ⟦ o ⟧ᵒ (vecs-agree (γ · V) v) ⟩ ⟦ o ⟧ᵒ (⟦ close-vec (γ · V) v ⟧ᵖˢ tt)
      ≡⟨ refl ⟩ ⟦ close-param (γ · V) (Param.pop o v) ⟧ᵖ tt ∎
    params-agree (γ ·﹝ x ╎ x₁ ╎ x₂ ﹞) (pvar (there i)) = params-agree γ (pvar i)
    params-agree (γ ·﹝ M ╎ p ╎ K ﹞) (pop o v) = cong ⟦ o ⟧ᵒ (vecs-agree (γ ·﹝ M ╎ p ╎ K ﹞) v)
    params-agree (γ · var i) (pvar here) = params-agree γ (pvar i)
    params-agree (γ · param t) (pvar here) = params-agree γ t

  mutual
    vals-agree : {Γ : Ctx} → (γ : GCM.MEnv Γ) → (𝐖 : Val Γ X) → ⟦ 𝐖 ⟧ᵛ ⟦ γ ⟧ᴱᴳ ≡ ⟦ omval-to-mval γ 𝐖 ⟧ⱽ
    vals-agree γ unit = refl
    vals-agree γ (pair 𝐕 𝐖) = cong₂ _,_ (vals-agree γ 𝐕) (vals-agree γ 𝐖)
    vals-agree γ (inl 𝐕) = cong inj₁ (vals-agree γ 𝐕)
    vals-agree γ (inr 𝐕) = cong inj₂ (vals-agree γ 𝐕)
    vals-agree γ (lam M) = cong (curry ⟦ M ⟧ᶜ) (envs-agree γ wkext-id)
    vals-agree (γ · 𝐖) (var here) = vals-agree γ 𝐖
    vals-agree (γ · 𝐖) (var (there i)) = vals-agree γ (var i)
    vals-agree (γ ·﹝ M ╎ p ╎ K ﹞) (var here) = funext (λ x → cong₂ (λ y z → ⟦ M ⟧ᶜ (y , x) z) (envs-agree γ wkext-id) (cstacks-agree K p γ))
    vals-agree (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)) = vals-agree γ (var i)
    vals-agree γ (param c) = params-agree γ c

    envs-agree : {Γ : Ctx} → (γ : GCM.MEnv Γ) → {π : Γ ⊇ Δ} → (p : WkExt π) → ⟦ π ⟧ʷ ⟦ γ ⟧ᴱᴳ ≡ ⟦ gcmenv-to-menv γ p ⟧ᴱ
    envs-agree ⋄ wkext-id = refl
    envs-agree (γ · 𝐖) {π = wk-cong π} wkext-id = cong₂ _,_ (envs-agree γ wkext-id) (vals-agree γ 𝐖)
    envs-agree (γ · 𝐖) {π = wk-wk π} (wkext-wk p) = envs-agree γ p
    envs-agree (γ ·﹝ M ╎ p ╎ K ﹞) wkext-id = cong₂ _,_ (envs-agree γ wkext-id) (funext (λ x → cong₂ (λ y z → ⟦ M ⟧ᶜ (y , x) z) (envs-agree γ wkext-id) (cstacks-agree K p γ)))
    envs-agree (γ ·﹝ M ╎ p₁ ╎ K ﹞) (wkext-wk p) = envs-agree γ p

    cstacks-rec-agree : (K : GCM.CStack Δ X) → {π : Γ ⊇ Δ} → (p : WkExt π) → (γ : GCM.MEnv Γ) → ⟦ K ⟧ᶜˢᴳ (⟦ p ⟧ʷˣ ⟦ γ ⟧ᴱᴳ) ≡ ⟦ gcmcstack-to-mcstack γ p K ⟧ᶜˢ
    cstacks-rec-agree ◻ p γ = refl
    cstacks-rec-agree (<_；_>∷_ M {π = π₁} p₁ K) {π = π} p γ =
       (< const (⟦ p ⟧ʷˣ ⟦ γ ⟧ᴱᴳ) , idf > ； τ ； (λ m k → m (λ a → ⟦ M ⟧ᶜ a k)) ； ⟦ K ⟧ᶜˢᴳ (⟦ p₁ ⟧ʷˣ (⟦ p ⟧ʷˣ ⟦ γ ⟧ᴱᴳ)))
      ≡⟨ cong (λ x → (< const x , idf > ； τ ； (λ m k → m (λ a → ⟦ M ⟧ᶜ a k)) ； ⟦ K ⟧ᶜˢᴳ (⟦ p₁ ⟧ʷˣ (⟦ p ⟧ʷˣ ⟦ γ ⟧ᴱᴳ)))) (envs-agree γ p) ⟩
       (< const ⟦ gcmenv-to-menv γ p ⟧ᴱ , idf > ； τ ； (λ m k → m (λ a → ⟦ M ⟧ᶜ a k)) ； ⟦ K ⟧ᶜˢᴳ (⟦ p₁ ⟧ʷˣ (⟦ p ⟧ʷˣ ⟦ γ ⟧ᴱᴳ)))
      ≡⟨ cong (λ x → < const ⟦ gcmenv-to-menv γ p ⟧ᴱ , idf > ； τ ； (λ m k → m (λ a → ⟦ M ⟧ᶜ a k)) ； ⟦ K ⟧ᶜˢᴳ (x ⟦ γ ⟧ᴱᴳ)) (wk-trans-sem π π₁) ⟩
       < const ⟦ gcmenv-to-menv γ p ⟧ᴱ , idf > ； τ ； (λ m k → m (λ a → ⟦ M ⟧ᶜ a k)) ； ⟦ K ⟧ᶜˢᴳ (⟦ wkext-trans p p₁ ⟧ʷˣ ⟦ γ ⟧ᴱᴳ)
      ≡⟨ cong (λ x → < const ⟦ gcmenv-to-menv γ p ⟧ᴱ , idf > ； τ ； (λ m k → m (λ a → ⟦ M ⟧ᶜ a k)) ； x) (cstacks-rec-agree K (wkext-trans p p₁) γ)  ⟩
       (< const ⟦ gcmenv-to-menv γ p ⟧ᴱ , idf > ； τ ； (λ m k → m (λ a → ⟦ M ⟧ᶜ a k)) ； ⟦ gcmcstack-to-mcstack γ (wkext-trans p p₁) K ⟧ᶜˢ) ∎

    cstacks-agree : (K : GCM.CStack Δ X) → {π : Γ ⊇ Δ} → (p : WkExt π) → (γ : GCM.MEnv Γ) → ⟦ K ⟧ᴷᴳ (⟦ p ⟧ʷˣ ⟦ γ ⟧ᴱᴳ) ≡ ⟦ gcmcstack-to-mcstack γ p K ⟧ᴷ
    cstacks-agree K p γ = funext (λ t → cong (λ x → x (η t) k₀) (cstacks-rec-agree K p γ))

  final-states-agree : {Γ : Ctx} → (γ : GCM.MEnv Γ) → (𝐖 : Val Γ ℛ) → {π : Γ ⊇ ε} → (p : WkExt π) → ⟦ GCM.⟨ γ ； 𝐖 ╎ p ╎ ◻ ⟩ ⟧ᶜꟴᴳ ≡ ⟦ gcmcstate-to-mcstate GCM.⟨ γ ； 𝐖 ╎ p ╎ ◻ ⟩ ⟧ᶜꟴ
  final-states-agree γ unit p = refl
  final-states-agree γ (pair 𝐕 𝐖) p = cong₂ (λ x y → x y) (cstacks-agree ◻ p γ) (cong₂ _,_ (vals-agree γ 𝐕) (vals-agree γ 𝐖))
  final-states-agree γ (inl 𝐕) p = cong₂ (λ x y → x y) (cstacks-agree ◻ p γ) (cong inj₁ (vals-agree γ 𝐕))
  final-states-agree γ (inr 𝐕) p = cong₂ (λ x y → x y) (cstacks-agree ◻ p γ) (cong inj₂ (vals-agree γ 𝐕))
  final-states-agree γ (lam M) p = cong₂ (λ x y → x y) (cstacks-agree ◻ p γ) (cong (curry ⟦ M ⟧ᶜ) (envs-agree γ wkext-id))
  final-states-agree γ (var i) p = cong₂ (λ x y → x y) (cstacks-agree ◻ p γ) (vals-agree γ (var i))
  final-states-agree γ (param c) p = cong₂ (λ x y → x y) (cstacks-agree ◻ p γ) (params-agree γ c)
\end{code}
