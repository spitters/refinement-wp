/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import RefinementWP.Compose
public import RefinementWP.Exact
public import RefinementWP.Step
public import RefinementWP.Tactic
public import Std.WP

/-!
# Relational compilation: the concrete program as the witness of a refinement

Relational compilation, in the sense of Rupicola (Pit-Claudel, Philipoom, Jamner, Erbsen,
Chlipala, "Relational compilation for performance-critical applications", PLDI 2022), proves
`∃ c, Refines ⊤ γ eps c a Q`: the concrete program `c` is the witness, assigned by proof search
driven by the head of the abstract program `a`. This module registers the compilation of a single
abstract call as an instance of `CompileCall`, whose concrete program is an output of instance
search, and the tactic `wrp_compile` composes the registered compilations along `pure` and `>>=`.

## Main definitions

* `CompileCall a c γ eps pre R`: the registered compilation of the abstract call `a` to the
  concrete call `c` under the condition `pre`, with return relation `R`; `c`, `pre` and `R` are
  outputs of instance search. A registered compilation is also a registered refinement
  (`RefinesCall.ofCompileCall`), so `wrp_step` uses it.
* `wrp_compile_step`: one compilation step, extended by `macro_rules`.
* `wrp_compile_rec`, `wrp_compile_side`: the recursion of the compiler over the goals that a
  step leaves, and the closing tactic at its side conditions.
* `wrp_compile`: the compiler, on a goal `∃ c, Refines P γ eps c a Q`, a goal
  `{c // Refines P γ eps c a Q}`, or a goal `Refines P γ eps c a Q` whose `c` is a metavariable
  or a given program.

## Main results

* `Refines.compile_pure`: `pure x` compiles to `pure y` when `y` is related to `x`.
* `Refines.compile_call`: a registered compilation proves the refinement of its call.
* `Refines.compile_bind_call`: a registered compilation followed by a continuation compiles to
  the concrete call followed by the compiled continuation.
* `Refines.compile_pure_bind`: `pure x >>= g` compiles as `g x`.

## Limits

The concrete and the abstract programs are values of monads `mc` and `ma` with `WPMonad`
instances, and the abstract monad is exact (`WPMonadExact`), as for `Refines.seq`; the
assertions of the concrete monad form a Heyting lattice. A continuation of a compiled call can
use the concrete value only: the concrete continuation is a metavariable `?k` applied to the
concrete value, so its abstract counterpart must become a function of that value. This holds when
the return relation of the call is a pure equation (an instance of `PurePre` whose proposition
is `cv = av`), which `wrp_compile` substitutes; at another relation a continuation that uses the
abstract value is not compiled. The conditions `pre` of the instances and the comparisons of
return relations are closed by assumption, reflexivity, `True.intro`, the order of the lattice,
and then `wrp_leaf`; a condition that none of them closes is left as a goal, so a condition that
fixes part of the concrete program by unification (`P ⊑ Q ?y x` at a `pure`) must be closed by
one of these. The parts of the concrete program that a step leaves open (the continuation of a
call, the value of a `pure`) are goals of data, which the compiler does not close itself: a later
step assigns them by unification. A goal `Refines` at which no step applies fails with a message
that names the three shapes the compiler accepts. The registry is indexed by the abstract call
alone, so two instances for one abstract call are tried in the order of instance priority, and
the compiler does not backtrack between them.
-/

@[expose] public section

set_option autoImplicit false

namespace RefinementWP

open Std.WP Lean.Order

universe u v w w'

/-! ## The registry -/

/-- The registered compilation of the abstract call `a` to the concrete call `c` along `γ` and
    `eps`. Instance search computes the concrete call `c`, its value type, the condition `pre`
    on the arguments and the return relation `R` from `a`; an instance whose arguments are
    variables registers the compilation of a function at all arguments. -/
class CompileCall {mc ma : Type v → Type u} [Monad mc] [Monad ma] {CPred APred : Type w}
    {CE AE : Type w'} [Assertion CPred] [Assertion APred] [Assertion CE] [Assertion AE]
    [WPMonad mc CPred CE] [WPMonad ma APred AE] {α' : Type v} {α : outParam (Type v)}
    (a : ma α') (c : outParam (mc α)) (γ : Concretization CPred APred) (eps : AE → CE)
    (pre : outParam Prop) (R : outParam (α → α' → CPred)) : Prop where
  /-- The refinement of `a` by `c`, when the arguments satisfy `pre`. -/
  refines : pre → Refines (CProg := mc α) (CVal := α) top γ eps c a R

section Rules

variable {mc ma : Type v → Type u} [Monad mc] [Monad ma] {CPred APred : Type w} {CE AE : Type w'}
  [Assertion CPred] [Assertion APred] [Assertion CE] [Assertion AE]
  [WPMonad mc CPred CE] [WPMonad ma APred AE]
  {γ : Concretization CPred APred} {eps : AE → CE} {α β α' β' : Type v} {P : CPred}

/-- A registered compilation is a registered refinement of the two calls. -/
instance (priority := low) RefinesCall.ofCompileCall {c : mc α} {a : ma α'} {pre : Prop}
    {R : α → α' → CPred} [h : CompileCall a c γ eps pre R] : RefinesCall c a γ eps pre R :=
  ⟨h.refines⟩

/-- `pure x` compiles to `pure y` under `P` when `P` entails the return relation at `y` and
    `x`. -/
theorem Refines.compile_pure [WPMonadExact ma] {y : α} {x : α'} {Q : α → α' → CPred}
    (h : P ⊑ Q y x) : Refines P γ eps (pure y : mc α) (pure x : ma α') Q := by
  apply wrp_intro
  intro Qa Ea
  rw [WPMonadExact.wp_pure_eq]
  refine PartialOrder.rel_trans ?_ (WPMonad.pure_le_wp_pure y _ _)
  refine PartialOrder.rel_trans ?_ (le_iSup _ x)
  exact meet_mono_left h

/-- A registered compilation proves the refinement of its calls under every precondition, at
    every weaker return relation, when the arguments satisfy its condition. -/
theorem Refines.compile_call [Heyting CPred] {c : mc α} {a : ma α'} {pre : Prop}
    {R Q : α → α' → CPred} [h : CompileCall a c γ eps pre R] (hpre : pre)
    (hQ : ∀ cv av, R cv av ⊑ Q cv av) : Refines P γ eps c a Q :=
  (h.refines hpre).mono (le_top P) hQ

/-- A registered compilation followed by a continuation: the concrete program is the registered
    call followed by a concrete continuation that refines the abstract one under the return
    relation of the call. -/
theorem Refines.compile_bind_call [Heyting CPred] [WPMonadExact ma] {c : mc α} {a : ma α'}
    {k : α → mc β} {g : α' → ma β'} {Q : β → β' → CPred} {pre : Prop} {R : α → α' → CPred}
    [CompileCall a c γ eps pre R] (hpre : pre)
    (hk : ∀ cv av, Refines (R cv av) γ eps (k cv) (g av) Q) :
    Refines P γ eps (c >>= k) (a >>= g) Q :=
  Refines.seq R (Refines.compile_call hpre fun _ _ => PartialOrder.rel_refl) hk

/-- `pure x >>= g` compiles as `g x`. -/
theorem Refines.compile_pure_bind [LawfulMonad ma] {c : mc β} {x : α'} {g : α' → ma β'}
    {Q : β → β' → CPred} (h : Refines P γ eps c (g x) Q) :
    Refines P γ eps c (pure x >>= g) Q := by
  simpa only [pure_bind] using h

/-- The identity rule of `Refines`, which `wrp_compile` uses to recognize a goal `Refines`. -/
theorem Refines.compile_goal {c : mc α} {a : ma α'} {Q : α → α' → CPred}
    (h : Refines P γ eps c a Q) : Refines P γ eps c a Q :=
  h

end Rules

end RefinementWP

end

/-! ## The tactic -/

public meta section

namespace RefinementWP

open Lean

/--
`wrp_compile_side` closes a side condition of a compilation step: a condition `pre` of a
registered compilation, a comparison of return relations, or the relation `P ⊑ Q y x` at a
`pure`. It tries assumption, `True.intro`, reflexivity, the order of the lattice and `wrp_leaf`,
and leaves the goal when none of them closes it.
-/
syntax (name := wrpCompileSide) "wrp_compile_side" : tactic

macro_rules
  | `(tactic| wrp_compile_side) =>
    `(tactic| open _root_.Std.WP _root_.Lean.Order in (
      first
        | with_reducible assumption
        | with_reducible exact True.intro
        | with_reducible rfl
        | exact fun _ _ => Lean.Order.PartialOrder.rel_refl
        | exact fun _ _ => rfl
        | exact fun _ _ => True.intro
        | exact fun _ _ _ _ => True.intro
        | exact Lean.Order.CompleteLattice.le_ofProp _ _ rfl
        | exact Lean.Order.le_top _
        | (intro _ _
           simp -failIfUnchanged only [Lean.Order.top_apply]
           exact Lean.Order.le_top _)
        | wrp_leaf
        | skip))

/--
`wrp_compile_step` makes one compilation step at a goal `Refines P γ eps c a Q`, whose concrete
program `c` is usually a metavariable, the first that applies:

1. a pure precondition `P` other than `⊤` (an instance of `PurePre`) becomes a hypothesis, which
   is substituted when it equates two variables;
2. a compilation of `a` registered as an instance of `CompileCall` assigns `c`;
3. for `a = a₁ >>= g` with a registered compilation of `a₁`, `c` becomes the registered call
   followed by a continuation, which is left to compile under the return relation of the call;
4. `pure x >>= g` becomes `g x`;
5. a sequence nested to the left is nested to the right;
6. `a = pure x` assigns `pure y` to `c`, with `y` fixed by the side condition `P ⊑ Q y x`.

The step is extended by `macro_rules`: an arm declared later is tried first, and the arms of this
module are tried when the later ones fail.
-/
syntax (name := wrpCompileStep) "wrp_compile_step" : tactic

macro_rules
  | `(tactic| wrp_compile_step) =>
    `(tactic| open _root_.Std.WP _root_.Lean.Order in (
      first
        | (fail_if_success (with_reducible_and_instances refine Iff.mpr refines_top_iff ?_))
          with_reducible_and_instances refine Refines.of_pure fun h => ?_
          try subst h
        | with_reducible_and_instances refine Refines.compile_call ?_ ?_
        | (with_reducible_and_instances refine' Refines.compile_bind_call ?_ fun cv av => ?_)
          all_goals try dsimp only
        | with_reducible_and_instances refine Refines.compile_pure_bind ?_
        | with_reducible_and_instances refine' Refines.bind_assoc ?_
        | with_reducible_and_instances refine' Refines.compile_pure ?_
        | fail "wrp_compile: expected a goal `Refines P γ eps c a Q` whose abstract program a \
            is (1) a call with a `CompileCall` instance, (2) `a₁ >>= g` with a₁ as in (1), a \
            `pure`, or a sequence, over an exact abstract monad, or (3) `pure x`"))

/--
`wrp_compile_guard_prop` succeeds, without changing the goal, when the goal is a proposition, and
fails when it is data, such as a part of the concrete program that a later step assigns.
-/
syntax (name := wrpCompileGuardProp) "wrp_compile_guard_prop" : tactic

macro_rules
  | `(tactic| wrp_compile_guard_prop) =>
    `(tactic| first
      | refine (?_ : (_ : Prop))
      | fail "wrp_compile_guard_prop: the goal is not a proposition")

/--
`wrp_compile_rec` runs `wrp_compile_step` on a goal `Refines` and again on each goal `Refines` it
leaves, and runs `wrp_compile_side` on the other goals it leaves. It fails when a step fails.
-/
syntax (name := wrpCompileRec) "wrp_compile_rec" : tactic

macro_rules
  | `(tactic| wrp_compile_rec) =>
    `(tactic| (wrp_compile_step <;>
      first
        | (fail_if_success with_reducible refine Refines.compile_goal ?_)
          first
            | (wrp_compile_guard_prop
               wrp_compile_side)
            | skip
        | wrp_compile_rec))

/--
`wrp_compile` proves `∃ c, Refines P γ eps c a Q`, or constructs `{c // Refines P γ eps c a Q}`,
with the concrete program `c` assigned by `wrp_compile_rec`. At a goal `Refines P γ eps c a Q` it
runs `wrp_compile_rec`, which then checks a given program `c` against the compiled one by
unification. The registry is the set of `CompileCall` instances, and the steps are extended by
`macro_rules` of `wrp_compile_step`.
-/
syntax (name := wrpCompile) "wrp_compile" : tactic

macro_rules
  | `(tactic| wrp_compile) =>
    `(tactic| (
      first
        | apply Exists.intro
        | apply Subtype.mk
        | skip
      wrp_compile_rec))

end RefinementWP

end

/-! ## Examples -/

@[expose] public section

namespace RefinementWP.CompileExamples

open Std.WP Lean.Order RefinementWP.TacticExamples

/-! ### Along the identity concretization -/

/-- The doubling of the state, as a predicate transformer. -/
def dblS : MonoPT Nat Unit :=
  optD fun a => some ((), a + a)

/-- The value of the state, as a predicate transformer. -/
def getS : MonoPT Nat Nat :=
  optD fun a => some (a, a)

/-- The doubling of the state, as an assignment. -/
def dblC : StateT Nat Option Unit :=
  modify fun n => n + n

/-- The registered compilation of `dblS` to `dblC`. -/
scoped instance dblC_compile :
    CompileCall dblS dblC Concretization.id (fun _ : Unit => bot) True (fun _ _ _ => True) where
  refines _ := by
    wrp_vcgen [dblC, dblS]
    all_goals grind

/-- The registered compilation of `getS` to `get`, with equal results. -/
scoped instance get_compile :
    CompileCall getS (get : StateT Nat Option Nat) Concretization.id (fun _ : Unit => bot) True
      (fun v b _ => v = b) where
  refines _ := by
    wrp_vcgen [getS]
    all_goals grind

/-- Two registered compilations and a `pure`, composed: the concrete program is the witness. -/
theorem compile_dbl_get :
    ∃ c : StateT Nat Option Nat, Refines top Concretization.id (fun _ : Unit => bot) c
      (do dblS; let v ← getS; pure (v + 1)) (fun v b _ => v = b) := by
  wrp_compile

/-- The concrete program of `compile_dbl_get`, as the first component of a subtype. -/
def dblGetProg : {c : StateT Nat Option Nat // Refines top Concretization.id
    (fun _ : Unit => bot) c (do dblS; let v ← getS; pure (v + 1)) (fun v b _ => v = b)} := by
  wrp_compile

example : dblGetProg.1 = (dblC >>= fun _ => get >>= fun v => pure (v + 1)) := rfl

/-- The program found by `wrp_compile`, stated: the compiler checks it by unification. -/
theorem compile_dbl_get_explicit :
    Refines top Concretization.id (fun _ : Unit => bot)
      (dblC >>= fun _ => get >>= fun v => pure (v + 1))
      (do dblS; let v ← getS; pure (v + 1)) (fun v b _ => v = b) := by
  wrp_compile

/-! ### A data refinement -/

/-- The registered compilation of `addFst n` to `addX n`. -/
scoped instance addX_compile (n : Nat) :
    CompileCall (StepExamples.addFst n) (StepExamples.addX n)
      (Concretization.ofStateRel RegsRel) (fun _ : Unit => bot) True (fun _ _ _ => True) :=
  ⟨fun _ => (StepExamples.addX_call n n).refines rfl⟩

/-- The registered compilation of `readFst` to `readX`. -/
scoped instance readX_compile :
    CompileCall StepExamples.readFst StepExamples.readX (Concretization.ofStateRel RegsRel)
      (fun _ : Unit => bot) True (fun v b _ => v = b) :=
  ⟨StepExamples.readX_call.refines⟩

/-- The registered compilation of the exchange of a pair to `swap`. -/
scoped instance swap_compile :
    CompileCall (optD fun a : Nat × Nat => some ((), (a.2, a.1))) swap
      (Concretization.ofStateRel RegsRel) (fun _ : Unit => bot) True (fun _ _ _ => True) :=
  ⟨fun _ => refines_swap⟩

/-- A data refinement compiled: the exchange of a pair, the read of its first component and the
    addition of the value read, compiled to register code. -/
theorem compile_swap_add :
    ∃ c : StateT Regs Option Unit, Refines top (Concretization.ofStateRel RegsRel)
      (fun _ : Unit => bot) c
      (do optD (fun a : Nat × Nat => some ((), (a.2, a.1)))
          let v ← StepExamples.readFst
          StepExamples.addFst v)
      (fun _ _ _ => True) := by
  wrp_compile

/-- The program found for `compile_swap_add`, stated. -/
theorem compile_swap_add_explicit :
    Refines top (Concretization.ofStateRel RegsRel) (fun _ : Unit => bot)
      (swap >>= fun _ => StepExamples.readX >>= fun v => StepExamples.addX v)
      (do optD (fun a : Nat × Nat => some ((), (a.2, a.1)))
          let v ← StepExamples.readFst
          StepExamples.addFst v)
      (fun _ _ _ => True) := by
  wrp_compile

end RefinementWP.CompileExamples

end
