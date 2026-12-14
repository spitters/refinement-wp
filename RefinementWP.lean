/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import RefinementWP.Frame
public import RefinementWP.WRP
public import RefinementWP.Compose
public import RefinementWP.Classes
public import RefinementWP.Galois
public import RefinementWP.Exact
public import RefinementWP.Tactic
public import RefinementWP.Leaf
public import RefinementWP.Step
public import RefinementWP.Sep
public import RefinementWP.Compile

/-!
# refinement-wp

The root of the package: the generic weakest refinement precondition `RefinementWP.gwrpOf` over a
concretization with a frame operator (`RefinementWP.Frame`), the weakest refinement precondition
`RefinementWP.wrp`, its instance at the meet, and its refinement judgement `RefinementWP.Refines`
(`RefinementWP.WRP`), their composition
(`RefinementWP.Compose`, `RefinementWP.Classes`), concretizations with an abstraction or a
right adjoint (`RefinementWP.Galois`), monads whose weakest precondition is exact at `pure` and
bind (`RefinementWP.Exact`), the tactic `wrp_vcgen` (`RefinementWP.Tactic`), the closing
tactic `wrp_leaf`, extended by `macro_rules` (`RefinementWP.Leaf`), the registry
`RefinesCall` with the tactics `wrp_step` and `wrp_steps` (`RefinementWP.Step`), the registry
`CompileCall` of compilations with the tactic `wrp_compile`, which finds the concrete program of
a refinement goal (`RefinementWP.Compile`), and the separating weakest refinement precondition `RefinementWP.swrp` over assertions with a separating
conjunction (`RefinementWP.Sep`).
-/
