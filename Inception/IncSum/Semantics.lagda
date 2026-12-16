\begin{code}
{-# OPTIONS --no-postfix-projections #-}

open import Inception.IncSum.Data

module Inception.IncSum.Semantics (𝒜 : Alg) (R : Set) where

open import Inception.IncSum.Syntax 𝒜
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
⟦ `ℓ ⟧ = 𝒟 → R
⟦ `𝓅 ⟧ = 𝒟

\end{code}
%</SemTy>

%<*SemCtx>
\begin{code}

open Sem ⟦_⟧

\end{code}
%</SemCtx>

\begin{code}

\end{code}
%<*SemTerms>
\begin{code}

recK : {X : Set} → R ^ 𝒟 × 𝒟 → K X
recK (k , p) _ = k p

incK : {X : Set} → (R ^ 𝒟 → K X) × (𝒟 → K X) → K X
incK (f , g) k = f (λ p → g p k) k

arg-sem : ⟦ Γ ⟧ˣ → {n : ℕ} → Vec (Γ ⊢ᵛ `𝓅) n → Vec 𝒟 n
arg-sem e [] = []
arg-sem e (var i ∷ a) = ⟦ i ⟧ᵐ e ∷ (arg-sem e a)
arg-sem e (dat D ∷ a) = D ∷ (arg-sem e a)
arg-sem e (op o args ∷ a) = Alg.apply 𝒜 o (arg-sem e args) ∷ (arg-sem e a)

mutual

  ⟦_⟧ᵛ : Γ ⊢ᵛ X → ⟦ Γ ⟧ˣ → ⟦ X ⟧
  ⟦ var i ⟧ᵛ = ⟦ i ⟧ᵐ
  ⟦ lam M ⟧ᵛ = curry ⟦ M ⟧ᶜ
  ⟦ pair V W ⟧ᵛ = < ⟦ V ⟧ᵛ , ⟦ W ⟧ᵛ >
  ⟦ inl V ⟧ᵛ ρ = inj₁ (⟦ V ⟧ᵛ ρ)
  ⟦ inr V ⟧ᵛ ρ = inj₂ (⟦ V ⟧ᵛ ρ)
  ⟦ unit ⟧ᵛ = const tt
  ⟦ dat D ⟧ᵛ = const D
  ⟦ op o a ⟧ᵛ e = (apply o (arg-sem e a))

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
  evalArgs : {n : ℕ} → Vec (Γ ⊢ᵛ `𝓅) n → ⟦ Γ ⟧ˣ → Vec 𝒟 n
  evalArgs [] e = []
  evalArgs (W ∷ a) e = evalVal W e ∷ evalArgs a e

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

  evalVal (dat V) γ = V
  evalVal (op o a) γ = apply o (evalArgs a γ)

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

  wk-args-coh : (e : ⟦ Γ ⟧ˣ) → (π : Γ ⊇ Δ) → {n : ℕ} → (a : Vec (Δ ⊢ᵛ `𝓅) n) → arg-sem e (wk-args π a) ≡ arg-sem (⟦ π ⟧ʷ e) a
  wk-args-coh e π [] = refl
  wk-args-coh e π (var i ∷ args) = cong₂ _∷_ (cong-app (wk-mem-coh π i) e) (wk-args-coh e π args)
  wk-args-coh e π (dat D ∷ args) = cong (D ∷_) (wk-args-coh e π args)
  wk-args-coh e π (op o args₁ ∷ args) = cong₂ _∷_ (cong (Alg.apply 𝒜 o) (wk-args-coh e π args₁)) (wk-args-coh e π args)

  wk-val-coh : (π : Γ ⊇ Δ) (W : Δ ⊢ᵛ X) → ⟦ wk-val π W ⟧ᵛ ≡ (⟦ π ⟧ʷ ； ⟦ W ⟧ᵛ)
  wk-val-coh π (var i) rewrite wk-mem-coh π i = refl
  wk-val-coh π (lam M) rewrite wk-comp-coh (wk-cong π) M = refl
  wk-val-coh π (pair V W) rewrite wk-val-coh π V | wk-val-coh π W = refl
  wk-val-coh π (inl V) rewrite wk-val-coh π V = refl
  wk-val-coh π (inr V) rewrite wk-val-coh π V = refl
  wk-val-coh π unit = refl
  wk-val-coh π (dat D) = refl
  wk-val-coh π (op o a) = funext (λ e → cong (Alg.apply 𝒜 o) (wk-args-coh e π a))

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

module TopLevel {ℛ : Ty} {k₀ : ⟦ ℛ ⟧ → R} where

  open import Inception.IncSum.GCMachine 𝒜 ℛ as GCM renaming (_→ᶜ_ to _→ᴳ_)
  open import Inception.IncSum.Machine 𝒜 ℛ as M renaming (_→ᶜ_ to _→ᴹ_; _→ᶜ*_ to _→ᴹ*_)

  open import Inception.IncSum.GCTranslation 𝒜 ℛ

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
    ⟦ datᵛ D ⟧ⱽ = D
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

  lookup-arg-correct : (γ : M.MEnv Γ) → (i : Γ ∋ `𝓅) → ⟦ i ⟧ᵐ ⟦ γ ⟧ᴱ ≡ M.lookup-arg γ  i
  lookup-arg-correct ⋄ ()
  lookup-arg-correct (γ · _) (there i) = lookup-arg-correct γ i
  lookup-arg-correct (γ · datᵛ D) here = refl

  eval-args-correct : (γ : M.MEnv Γ) → {n : ℕ} → (a : Vec (Γ ⊢ᵛ `𝓅) n) → arg-sem ⟦ γ ⟧ᴱ a ≡ M.eval-args a γ
  eval-args-correct ⋄ [] = refl
  eval-args-correct ⋄ (dat D ∷ a) = cong (D ∷_) (eval-args-correct ⋄ a)
  eval-args-correct ⋄ (op o args ∷ a) = cong₂ _∷_ (cong (apply o) (eval-args-correct ⋄ args)) (eval-args-correct ⋄ a)
  eval-args-correct (γ · 𝐖) [] = eval-args-correct γ []
  eval-args-correct (γ · 𝐖) (var i ∷ a) = cong₂ _∷_ (lookup-arg-correct (γ · 𝐖) i) (eval-args-correct (γ · 𝐖) a)
  eval-args-correct (γ · 𝐖) (dat D ∷ a) = cong (D ∷_) (eval-args-correct (γ · 𝐖) a)
  eval-args-correct (γ · 𝐖) (op o args ∷ a) = cong₂ _∷_ (cong (apply o) (eval-args-correct (γ · 𝐖) args)) (eval-args-correct (γ · 𝐖) a)

  eval-correct : (W : Γ ⊢ᵛ X) → (γ : M.MEnv Γ) → ⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ ≡ ⟦ M.eval W γ ⟧ⱽ
  eval-correct (var i) γ = lookup-eq i γ
  eval-correct (lam M) γ = refl
  eval-correct (pair V W) γ = cong₂ _,_ (eval-correct V γ) (eval-correct W γ)
  eval-correct (inl V) γ = cong inj₁ (eval-correct V γ)
  eval-correct (inr V) γ = cong inj₂ (eval-correct V γ)
  eval-correct unit γ = refl
  eval-correct (dat D) γ = refl
  eval-correct (op o a) γ = cong (apply o) (eval-args-correct γ a)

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

  proj₁-val-eq : (𝐖 : MVal (X `× Y)) → proj₁ ⟦ 𝐖 ⟧ⱽ ≡ ⟦ proj₁-val 𝐖 ⟧ⱽ
  proj₁-val-eq (pairᵛ 𝐕 𝐖) = refl

  proj₂-val-eq : (𝐖 : MVal (X `× Y)) → proj₂ ⟦ 𝐖 ⟧ⱽ ≡ ⟦ proj₂-val 𝐖 ⟧ⱽ
  proj₂-val-eq (pairᵛ 𝐕 𝐖) = refl

  eval-proj₁-eq : (W : Γ ⊢ᵛ (X `× Y)) → (γ : M.MEnv Γ) → (proj₁ (⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ)) ≡ ⟦ proj₁-val (M.eval W γ) ⟧ⱽ
  eval-proj₁-eq W γ = trans (cong proj₁ (eval-correct W γ)) (proj₁-val-eq (M.eval W γ))

  eval-proj₂-eq : (W : Γ ⊢ᵛ (X `× Y)) → (γ : M.MEnv Γ) → (proj₂ (⟦ W ⟧ᵛ ⟦ γ ⟧ᴱ)) ≡ ⟦ proj₂-val (M.eval W γ) ⟧ⱽ
  eval-proj₂-eq W γ = trans (cong proj₂ (eval-correct W γ)) (proj₂-val-eq (M.eval W γ))

  eval-case₀-eq : (𝐕 : M.MVal (X `+ Y)) → (M : (Γ ∙ X) ⊢ᶜ Z) → (N : (Γ ∙ Y) ⊢ᶜ Z) → (γ : M.MEnv Γ) → (K₁ : M.CStack Z) → (Data.Sum.[_,_] {C = λ _ → K ⟦ Z ⟧} ⟦ M ⟧ᶜ ⟦ N ⟧ᶜ) (distl (⟦ γ ⟧ᴱ , ⟦ 𝐕 ⟧ⱽ)) ⟦ K₁ ⟧ᴷ ≡ ⟦ M.eval-case₀ 𝐕 M N γ K₁ ⟧ᶜꟴ
  eval-case₀-eq (inlᵛ 𝐕) M N γ K₁ = refl
  eval-case₀-eq (inrᵛ 𝐕) M N γ K₁ = refl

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
     ⟦ M ⟧ᶜ ((⟦ γ ⟧ᴱ , ⟦ proj₁-val (M.eval W γ) ⟧ⱽ) , ⟦ proj₂-val (M.eval W γ) ⟧ⱽ) ⟦ K ⟧ᴷ ∎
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
    ⟦ γ · 𝐖 ⟧ᴱᴳ = ⟦ γ ⟧ᴱᴳ , (⟦ 𝐖 ⟧ⱽᴳ ⟦ γ ⟧ᴱᴳ)
    ⟦ γ ·﹝ M ╎ p ╎ K ﹞ ⟧ᴱᴳ =
      let
        a = ⟦ M ⟧ᶜ
      in
      ⟦ γ ⟧ᴱᴳ , λ x → ⟦ M ⟧ᶜ (⟦ γ ⟧ᴱᴳ , x) (⟦ K ⟧ᴷᴳ (⟦ p ⟧ʷˣ ⟦ γ ⟧ᴱᴳ))

    ⟦_⟧ⱽᴳ : (𝐖 : GCM.OMVal Γ X) → ⟦ Γ ⟧ˣ → ⟦ X ⟧
    ⟦ unit ⟧ⱽᴳ e = tt
    ⟦ pair 𝐕 𝐖 ⟧ⱽᴳ e = ⟦ 𝐕 ⟧ⱽᴳ e , ⟦ 𝐖 ⟧ⱽᴳ e
    ⟦ inl 𝐕 ⟧ⱽᴳ e = inj₁ (⟦ 𝐕 ⟧ⱽᴳ e)
    ⟦ inr 𝐕 ⟧ⱽᴳ e = inj₂ (⟦ 𝐕 ⟧ⱽᴳ e)
    ⟦ lam M ⟧ⱽᴳ e = (curry ⟦ M ⟧ᶜ) e
    ⟦ var i ⟧ⱽᴳ e = ⟦ i ⟧ᵐ e
    ⟦ dat D ⟧ⱽᴳ e = D

    ⟦_⟧ᶜˢᴳ : GCM.CStack Γ X → ⟦ Γ ⟧ˣ → K ⟦ X ⟧ → K ⟦ ℛ ⟧
    ⟦ ◻ ⟧ᶜˢᴳ tt = idf
    ⟦ < M ； p >∷ K ⟧ᶜˢᴳ e = < const e , idf > ； τ ； (⟦ M ⟧ᶜ *) ； ⟦ K ⟧ᶜˢᴳ (⟦ p ⟧ʷˣ e)

    ⟦_⟧ᴷᴳ : GCM.CStack Γ X → ⟦ Γ ⟧ˣ → ⟦ X ⟧ → R
    ⟦_⟧ᴷᴳ K e t = (⟦ K ⟧ᶜˢᴳ e) (η t) k₀

  ⟦_⟧ᶜꟴᴳ : GCM.CState → R
  ⟦ ⟨ γ ； 𝐖 ╎ p ╎ K ⟩ ⟧ᶜꟴᴳ = (η (⟦ 𝐖 ⟧ⱽᴳ ⟦ γ ⟧ᴱᴳ)) (⟦ K ⟧ᴷᴳ (⟦ p ⟧ʷˣ ⟦ γ ⟧ᴱᴳ))
  ⟦ ⟨ γ ╎ M ╎ p ╎ K ⟩ ⟧ᶜꟴᴳ = ⟦ M ⟧ᶜ ⟦ γ ⟧ᴱᴳ (⟦ K ⟧ᴷᴳ (⟦ p ⟧ʷˣ ⟦ γ ⟧ᴱᴳ))

  initial-states-agree : (M : ε ⊢ᶜ ℛ) → ⟦ GCM.⟨ GCM.⋄ ╎ M ╎ wkext-id ╎ GCM.◻ ⟩ ⟧ᶜꟴᴳ ≡ ⟦ gcmcstate-to-mcstate GCM.⟨ GCM.⋄ ╎ M ╎ wkext-id ╎ GCM.◻ ⟩ ⟧ᶜꟴ
  initial-states-agree M = refl

  open Reduction _→ᴹ_ renaming (_~>*_ to _→ᴹ*_; Normal to Normalᴹ; Step? to Step?ᴹ)
  open Reduction _→ᴳ_ renaming (_~>*_ to _→ᴳ*_; Normal to Normalᴳ; Step? to Step?ᴳ)

  mutual
    vals-agree : {Γ : Ctx} → (γ : GCM.MEnv Γ) → (𝐖 : OMVal Γ X) → ⟦ 𝐖 ⟧ⱽᴳ ⟦ γ ⟧ᴱᴳ ≡ ⟦ omval-to-mval γ 𝐖 ⟧ⱽ
    vals-agree γ unit = refl
    vals-agree γ (pair 𝐕 𝐖) = cong₂ _,_ (vals-agree γ 𝐕) (vals-agree γ 𝐖)
    vals-agree γ (inl 𝐕) = cong inj₁ (vals-agree γ 𝐕)
    vals-agree γ (inr 𝐕) = cong inj₂ (vals-agree γ 𝐕)
    vals-agree γ (lam M) = cong (curry ⟦ M ⟧ᶜ) (envs-agree γ wkext-id)
    vals-agree (γ · 𝐖) (var here) = vals-agree γ 𝐖
    vals-agree (γ · 𝐖) (var (there i)) = vals-agree γ (var i)
    vals-agree (γ ·﹝ M ╎ p ╎ K ﹞) (var here) = funext (λ x → cong₂ (λ y z → ⟦ M ⟧ᶜ (y , x) z) (envs-agree γ wkext-id) (cstacks-agree K p γ))
    vals-agree (γ ·﹝ M ╎ p ╎ K ﹞) (var (there i)) = vals-agree γ (var i)
    vals-agree γ (dat N) = refl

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

  final-states-agree : {Γ : Ctx} → (γ : GCM.MEnv Γ) → (𝐖 : OMVal Γ ℛ) → {π : Γ ⊇ ε} → (p : WkExt π) → ⟦ GCM.⟨ γ ； 𝐖 ╎ p ╎ ◻ ⟩ ⟧ᶜꟴᴳ ≡ ⟦ gcmcstate-to-mcstate GCM.⟨ γ ； 𝐖 ╎ p ╎ ◻ ⟩ ⟧ᶜꟴ
  final-states-agree γ unit p = refl
  final-states-agree γ (pair 𝐕 𝐖) p = cong₂ (λ x y → x y) (cstacks-agree ◻ p γ) (cong₂ _,_ (vals-agree γ 𝐕) (vals-agree γ 𝐖))
  final-states-agree γ (inl 𝐕) p = cong₂ (λ x y → x y) (cstacks-agree ◻ p γ) (cong inj₁ (vals-agree γ 𝐕))
  final-states-agree γ (inr 𝐕) p = cong₂ (λ x y → x y) (cstacks-agree ◻ p γ) (cong inj₂ (vals-agree γ 𝐕))
  final-states-agree γ (lam M) p = cong₂ (λ x y → x y) (cstacks-agree ◻ p γ) (cong (curry ⟦ M ⟧ᶜ) (envs-agree γ wkext-id))
  final-states-agree γ (var i) p = cong₂ (λ x y → x y) (cstacks-agree ◻ p γ) (vals-agree γ (var i))
  final-states-agree γ (dat N) p = refl
\end{code}
