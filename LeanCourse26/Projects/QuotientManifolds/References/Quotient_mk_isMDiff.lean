/-
# Project for Lean Course 2026 Quotient map is C^n
Project participants: Jinghao Xu, Theodor Müller
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Topology.Covering.Quotient
public import LeanProject.LeanCourse26.Projects.QuotientManifolds.References.Quotient-original

/-!
# Quotients of manifolds

This file contains results about quotients of manifolds by group actions.

## Main results

* `MulAction.instChartedSpaceQuotient`: a choice of charted space structure on the quotient of a
  charted space by a free, properly discontinuous group action.
* `MulAction.isManifold_quotient_of_contMDiffConstSMul`: if, additionally, the action is `C^n`,
  the quotient is a `C^n` manifold.

## TODO

* if the action is free, properly discontinuous and `C^n`, the projection `M → M⧸G` is `C^n`.

## Tags

smooth manifold, smooth action, quotient manifold
-/

public noncomputable section

open scoped ContDiff Manifold

namespace MulAction

variable {M : Type*} [TopologicalSpace M]
  {G : Type*} [Group G] [MulAction G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M]
  [T2Space M] [LocallyCompactSpace M]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H M]

#check orbitRel.Quotient.orbit_mk

/-variable {q := orbitRel.Quotient.orbit_mk}
-/

namespace orbitRel.Quotient

/-!
## Main Result: the quotien map is C^n
-/


variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} [IsManifold I n M][isManifold_quotient_of_contMDiffConstSMul]

open orbitRel.Quotient IsManifold

def q : M → orbitRel.Quotient G M := fun m ↦ ⟦m⟧


theorem quotient_mkisMDiff [ContMDiffConstSMul I n G M] : CMDiff n q := by
  sorry
