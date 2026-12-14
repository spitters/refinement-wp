/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Std.WP
/-!
# Frame-parametric weakest refinement precondition

A concretization with a frame operator `FConc` carries the concretization map `pred`, a
binary operator `sep` on concrete assertions and its residual `wand`. The generic weakest
refinement precondition `gwrpOf` is defined from an `FConc`, a concrete transformer
`W : (CVal → Ω) → AE → Ω` and an abstract transformer `a`:
`gwrpOf γ W a Q = ⨅ Qa Ea, γ.wand (γ.pred (a Qa Ea)) (W (γ.post Q Qa) Ea)`.
With `sep` the meet and `wand` the Heyting implication this is the lattice `wrp`; with `sep` the
separating conjunction it is the separation-logic variant. No law of the frame is a field: the
laws are propositions assumed by each rule (`FConc.Intro`, `FConc.Elim`, `FConc.Residual`,
`FConc.IsSep`).

## Main definitions

* `FConc`: concretization with frame operator and residual; `FConc.post`, `FConc.relComp`,
  `FConc.comp`.
* `gwrpOf`: the generic weakest refinement precondition.
* `FConc.Intro`, `FConc.Elim`, `FConc.Residual`, `FConc.IsSep`: the laws of the frame.

## Main results

* `gwrpOf_intro`, `gwrpOf_transport`, `le_gwrpOf_iff`: introduction and elimination.
* `gwrpOf_mono`, `gwrpOf_pure`, `gwrpOf_bind`: consequence, return, sequencing.
* `gwrpOf_frame`: framing into the postcondition.
* `gwrpOf_vcomp`: vertical pasting with a frame operator at each level.
* `gwrpOf_le_of_frame_le`: comparison of two frame operators on one assertion type.
-/

@[expose] public section

set_option autoImplicit false

namespace RefinementWP

open Std.WP Lean.Order
open Lean.Order.PartialOrder (rel_refl rel_trans rel_antisymm rel_of_eq)

universe u v v' v'' w w' w'' z z' z''

/-! ## Definitions -/

/-- A concretization `pred` from abstract assertions `A` to concrete assertions `Ω`, with a
frame operator `sep` and its residual `wand` on `Ω`. No law is a field. -/
structure FConc (Ω : Type w) (A : Type w') where
  /-- The concrete assertion of an abstract assertion. -/
  pred : A → Ω
  /-- The frame operator on concrete assertions. -/
  sep : Ω → Ω → Ω
  /-- The residual of `sep`. -/
  wand : Ω → Ω → Ω

section Def

variable {CVal : Type v} {AVal : Type v'} {Ω : Type w} {A : Type w'} {AE : Type z'} [Assertion Ω]

/-- The concrete postcondition of a return relation `Q` and an abstract postcondition `Qa`. -/
noncomputable def FConc.post (γ : FConc Ω A) (Q : CVal → AVal → Ω) (Qa : AVal → A) :
    CVal → Ω :=
  fun v => iSup fun w => γ.sep (Q v w) (γ.pred (Qa w))

/-- The generic weakest refinement precondition of a concrete transformer `W` against an
abstract transformer `a`, at the return relation `Q`. -/
noncomputable def gwrpOf (γ : FConc Ω A) (W : (CVal → Ω) → AE → Ω)
    (a : (AVal → A) → AE → A) (Q : CVal → AVal → Ω) : Ω :=
  iInf fun Qa : AVal → A => iInf fun Ea : AE =>
    γ.wand (γ.pred (a Qa Ea)) (W (γ.post Q Qa) Ea)

/-- Introduction law of the residual: `sep p q ⊑ r` gives `p ⊑ wand q r`. -/
def FConc.Intro (γ : FConc Ω A) : Prop := ∀ {p q r : Ω}, γ.sep p q ⊑ r → p ⊑ γ.wand q r

/-- Elimination law of the residual: `p ⊑ wand q r` gives `sep p q ⊑ r`. -/
def FConc.Elim (γ : FConc Ω A) : Prop := ∀ {p q r : Ω}, p ⊑ γ.wand q r → γ.sep p q ⊑ r

/-- The residual law: `wand` is right adjoint to `sep`. -/
def FConc.Residual (γ : FConc Ω A) : Prop :=
  ∀ {p q r : Ω}, p ⊑ γ.wand q r ↔ γ.sep p q ⊑ r

theorem FConc.Residual.intro {γ : FConc Ω A} (h : γ.Residual) : γ.Intro := fun h' => h.2 h'

theorem FConc.Residual.elim {γ : FConc Ω A} (h : γ.Residual) : γ.Elim := fun h' => h.1 h'

variable {γ : FConc Ω A} {W : (CVal → Ω) → AE → Ω} {a : (AVal → A) → AE → A}
  {Q : CVal → AVal → Ω} {P : Ω}

/-- Introduction rule: it suffices to bound the framed precondition at each abstract
postcondition. -/
theorem gwrpOf_intro (hi : γ.Intro)
    (h : ∀ Qa Ea, γ.sep P (γ.pred (a Qa Ea)) ⊑ W (γ.post Q Qa) Ea) : P ⊑ gwrpOf γ W a Q :=
  le_iInf _ _ fun Qa => le_iInf _ _ fun Ea => hi (h Qa Ea)

/-- Elimination rule. -/
theorem gwrpOf_transport (he : γ.Elim) (h : P ⊑ gwrpOf γ W a Q) (Qa : AVal → A) (Ea : AE) :
    γ.sep P (γ.pred (a Qa Ea)) ⊑ W (γ.post Q Qa) Ea :=
  he (rel_trans h (rel_trans (iInf_le _ Qa) (iInf_le _ Ea)))

/-- Introduction and elimination of `gwrpOf` as one equivalence. -/
theorem le_gwrpOf_iff (hγ : γ.Residual) :
    P ⊑ gwrpOf γ W a Q ↔ ∀ Qa Ea, γ.sep P (γ.pred (a Qa Ea)) ⊑ W (γ.post Q Qa) Ea :=
  ⟨fun h Qa Ea => gwrpOf_transport hγ.elim h Qa Ea, fun h => gwrpOf_intro hγ.intro h⟩

end Def

/-- The laws of a separating frame: residual, monotone, symmetric, associative. -/
structure FConc.IsSep {Ω : Type w} {A : Type w'} [Assertion Ω] (γ : FConc Ω A) : Prop where
  /-- `wand` is the residual of `sep`. -/
  residual : γ.Residual
  /-- `sep` is monotone in both arguments. -/
  mono : ∀ {p p' q q' : Ω}, p ⊑ p' → q ⊑ q' → γ.sep p q ⊑ γ.sep p' q'
  /-- `sep` is symmetric. -/
  symm : ∀ {p q : Ω}, γ.sep p q ⊑ γ.sep q p
  /-- `sep` is associative. -/
  assoc : ∀ {p q r : Ω}, γ.sep (γ.sep p q) r ⊑ γ.sep p (γ.sep q r)

/-! ## Rules -/

section Rules

variable {CVal : Type v} {AVal : Type v'} {Ω : Type w} {A : Type w'} {AE : Type z'} [Assertion Ω]
variable {γ : FConc Ω A} {W W' : (CVal → Ω) → AE → Ω} {a a' : (AVal → A) → AE → A}
  {Q Q' : CVal → AVal → Ω} {P : Ω}

/-- A residual frame distributes over a supremum on the left, as an inequality. -/
theorem iSup_sep_le (hγ : γ.Residual) {ι : Sort u} (f : ι → Ω) (q : Ω) :
    γ.sep (iSup f) q ⊑ iSup fun i => γ.sep (f i) q :=
  hγ.1 <| iSup_le _ _ fun i => hγ.2 (le_iSup (fun i => γ.sep (f i) q) i)

/-- Consequence in the return relation. -/
theorem gwrpOf_mono (hγ : γ.Residual) (hl : ∀ {p p' q : Ω}, p ⊑ p' → γ.sep p q ⊑ γ.sep p' q)
    (hW : ∀ {R R' : CVal → Ω} Ea, (∀ v, R v ⊑ R' v) → W R Ea ⊑ W R' Ea)
    (hQ : ∀ v w, Q v w ⊑ Q' v w) : gwrpOf γ W a Q ⊑ gwrpOf γ W a Q' :=
  (le_gwrpOf_iff hγ).2 fun Qa Ea => rel_trans ((le_gwrpOf_iff hγ).1 rel_refl Qa Ea) <|
    hW Ea fun v => iSup_le _ _ fun w =>
      rel_trans (hl (hQ v w)) (le_iSup (fun w => γ.sep (Q' v w) (γ.pred (Qa w))) w)

/-- Return rule. -/
theorem gwrpOf_pure (hγ : γ.Intro) (v : CVal) (w : AVal) (hW : ∀ R Ea, R v ⊑ W R Ea) :
    Q v w ⊑ gwrpOf γ W (fun Qa _ => Qa w) Q :=
  gwrpOf_intro hγ fun Qa Ea =>
    rel_trans (le_iSup (fun w => γ.sep (Q v w) (γ.pred (Qa w))) w) (hW (γ.post Q Qa) Ea)

/-- Sequencing rule over concrete transformers. -/
theorem gwrpOf_bind {CVal' : Type v} {AVal' : Type v''} (hγ : γ.Residual)
    (hr : ∀ {p q q' : Ω}, q ⊑ q' → γ.sep p q ⊑ γ.sep p q')
    {Wf : CVal → (CVal' → Ω) → AE → Ω} {Wcf : (CVal' → Ω) → AE → Ω}
    {g : AVal → (AVal' → A) → AE → A} {ab : (AVal' → A) → AE → A} {R : CVal' → AVal' → Ω}
    (hW : ∀ {R R' : CVal → Ω} Ea, (∀ v, R v ⊑ R' v) → W R Ea ⊑ W R' Ea)
    (hbind : ∀ S Ea, W (fun v => Wf v S Ea) Ea ⊑ Wcf S Ea)
    (hab : ∀ Qb Ea, γ.pred (ab Qb Ea) ⊑ γ.pred (a (fun w => g w Qb Ea) Ea)) :
    gwrpOf γ W a (fun v w => gwrpOf γ (Wf v) (g w) R) ⊑ gwrpOf γ Wcf ab R :=
  (le_gwrpOf_iff hγ).2 fun Qb Ea => rel_trans (hr (hab Qb Ea)) <|
    rel_trans ((le_gwrpOf_iff hγ).1 rel_refl _ Ea) <|
      rel_trans (hW Ea fun _ => iSup_le _ _ fun _ => (le_gwrpOf_iff hγ).1 rel_refl Qb Ea)
        (hbind _ Ea)

/-- Framing rule: a frame `F` is moved into the return relation. -/
theorem gwrpOf_frame (hγ : γ.IsSep) {F : Ω}
    (hW : ∀ {R R' : CVal → Ω} Ea, (∀ v, R v ⊑ R' v) → W' R Ea ⊑ W' R' Ea)
    (hF : ∀ R Ea, γ.sep (W R Ea) F ⊑ W' (fun v => γ.sep (R v) F) Ea) :
    γ.sep (gwrpOf γ W a Q) F ⊑ gwrpOf γ W' a (fun v w => γ.sep (Q v w) F) := by
  have comm : ∀ {p q r : Ω}, γ.sep (γ.sep p q) r ⊑ γ.sep (γ.sep p r) q := fun {p q r} =>
    rel_trans hγ.assoc <| rel_trans (hγ.mono rel_refl hγ.symm) <|
      rel_trans hγ.symm <| rel_trans hγ.assoc <| rel_trans hγ.symm <|
        rel_trans hγ.assoc hγ.symm
  refine (le_gwrpOf_iff hγ.residual).2 fun Qa Ea => rel_trans comm <|
    rel_trans (hγ.mono ((le_gwrpOf_iff hγ.residual).1 rel_refl Qa Ea) rel_refl) <|
      rel_trans (hF _ Ea) <| hW Ea fun v => rel_trans (iSup_sep_le hγ.residual _ _) <|
        iSup_le _ _ fun w => rel_trans comm
          (le_iSup (fun w => γ.sep (γ.sep (Q v w) F) (γ.pred (Qa w))) w)

/-- Comparison of two frame operators on one assertion type with the same concretization. -/
theorem gwrpOf_le_of_frame_le {γ' : FConc Ω A} (hγ : γ.Residual) (hγ' : γ'.Residual)
    (hpred : ∀ x, γ'.pred x = γ.pred x)
    (hW : ∀ {R R' : CVal → Ω} Ea, (∀ v, R v ⊑ R' v) → W R Ea ⊑ W R' Ea)
    (hpre : ∀ p x, γ'.sep p (γ.pred x) ⊑ γ.sep p (γ.pred x))
    (hpost : ∀ v w x, γ.sep (Q v w) (γ.pred x) ⊑ γ'.sep (Q v w) (γ.pred x)) :
    gwrpOf γ W a Q ⊑ gwrpOf γ' W a Q :=
  (le_gwrpOf_iff hγ').2 fun Qa Ea => by
    rw [hpred]
    exact rel_trans (hpre _ _) <| rel_trans ((le_gwrpOf_iff hγ).1 rel_refl Qa Ea) <|
      hW Ea fun v => iSup_le _ _ fun w => rel_trans (hpost v w _) <| by
        rw [← hpred]; exact le_iSup (fun w => γ'.sep (Q v w) (γ'.pred (Qa w))) w

end Rules

/-! ## Vertical pasting -/

section Pasting

variable {CVal : Type v} {BVal : Type v'} {AVal : Type v''}
  {Ω : Type w} {B : Type w'} {A : Type w''} {BE : Type z'} {AE : Type z''}
  [Assertion Ω] [Assertion B]

/-- The composite of two frame concretizations: the outer frame operator on the composed map. -/
def FConc.comp (γ₂ : FConc Ω B) (γ₁ : FConc B A) : FConc Ω A :=
  ⟨fun y => γ₂.pred (γ₁.pred y), γ₂.sep, γ₂.wand⟩

/-- The composite return relation, through the outer concretization. -/
noncomputable def FConc.relComp (γ₂ : FConc Ω B) (Q₂ : CVal → BVal → Ω)
    (Q₁ : BVal → AVal → B) : CVal → AVal → Ω :=
  fun v x => iSup fun w => γ₂.sep (Q₂ v w) (γ₂.pred (Q₁ w x))

/-- Vertical pasting with a different frame operator at each level. -/
theorem gwrpOf_vcomp {γ₂ : FConc Ω B} {γ₁ : FConc B A}
    {W₂ : (CVal → Ω) → BE → Ω} {W₁ : (BVal → B) → BE → B} {eps₁ : AE → BE}
    {a : (AVal → A) → AE → A} {P₂ : Ω} {P₁ : B}
    {Q₂ : CVal → BVal → Ω} {Q₁ : BVal → AVal → B}
    (h₂γ : γ₂.IsSep) (h₁γ : γ₁.Residual)
    (hW : ∀ {R R' : CVal → Ω} Ea, (∀ v, R v ⊑ R' v) → W₂ R Ea ⊑ W₂ R' Ea)
    (hmono : ∀ {p q : B}, p ⊑ q → γ₂.pred p ⊑ γ₂.pred q)
    (hsup : ∀ f : AVal → B, γ₂.pred (iSup f) ⊑ iSup fun x => γ₂.pred (f x))
    (hlax : ∀ y, γ₂.sep (γ₂.pred P₁) (γ₂.pred (γ₁.pred y)) ⊑ γ₂.pred (γ₁.sep P₁ (γ₁.pred y)))
    (hoplax : ∀ w x y, γ₂.pred (γ₁.sep (Q₁ w x) (γ₁.pred y)) ⊑
      γ₂.sep (γ₂.pred (Q₁ w x)) (γ₂.pred (γ₁.pred y)))
    (h₁ : P₁ ⊑ gwrpOf γ₁ (fun R e => W₁ R (eps₁ e)) a Q₁)
    (h₂ : P₂ ⊑ gwrpOf γ₂ W₂ W₁ Q₂) :
    γ₂.sep P₂ (γ₂.pred P₁) ⊑
      gwrpOf (γ₂.comp γ₁) (fun R e => W₂ R (eps₁ e)) a (γ₂.relComp Q₂ Q₁) := by
  have assoc' : ∀ {p q r : Ω}, γ₂.sep p (γ₂.sep q r) ⊑ γ₂.sep (γ₂.sep p q) r := fun {p q r} =>
    rel_trans h₂γ.symm <| rel_trans h₂γ.assoc <| rel_trans h₂γ.symm <|
      rel_trans h₂γ.assoc h₂γ.symm
  have sep_iSup : ∀ (p : Ω) (f : AVal → Ω), γ₂.sep p (iSup f) ⊑ iSup fun i => γ₂.sep p (f i) :=
    fun p f => rel_trans h₂γ.symm <| rel_trans (iSup_sep_le h₂γ.residual f p) <|
      iSup_le _ _ fun i => rel_trans h₂γ.symm (le_iSup (fun i => γ₂.sep p (f i)) i)
  refine (le_gwrpOf_iff (γ := γ₂.comp γ₁) h₂γ.residual).2 fun Qa Ea => ?_
  refine rel_trans h₂γ.assoc <| rel_trans (h₂γ.mono rel_refl
    (rel_trans (hlax _) (hmono ((le_gwrpOf_iff h₁γ).1 h₁ Qa Ea)))) ?_
  refine rel_trans ((le_gwrpOf_iff h₂γ.residual).1 h₂ _ _) (hW _ fun v => ?_)
  refine iSup_le _ _ fun w => ?_
  refine rel_trans (h₂γ.mono rel_refl (hsup _)) <| rel_trans (sep_iSup _ _) ?_
  refine iSup_le _ _ fun x => ?_
  refine rel_trans (h₂γ.mono rel_refl (hoplax w x (Qa x))) <| rel_trans assoc' ?_
  exact rel_trans (h₂γ.mono (le_iSup (fun w => γ₂.sep (Q₂ v w) (γ₂.pred (Q₁ w x))) w) rel_refl)
    (le_iSup (fun x => γ₂.sep (γ₂.relComp Q₂ Q₁ v x) (γ₂.pred (γ₁.pred (Qa x)))) x)

end Pasting

end RefinementWP
