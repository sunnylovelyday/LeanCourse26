/-
# Project for Lean Course 2026 Quotient map is C^n
Project participants: Jinghao Xu, Theodor Müller
-/

module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Topology.Covering.Quotient
public import LeanCourse26.Projects.QuotientManifolds.References.Quotient_original

#click_suggestions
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

namespace orbitRel.Quotient

/-!
## Main Result: the quotien map is C^n
-/


variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} [IsManifold I n M]

open orbitRel.Quotient IsManifold

variable (G M) in
def q : M → orbitRel.Quotient G M := fun m ↦ ⟦m⟧

variable (G M) in
def q' := (Quotient.mk (orbitRel G M))

example : q = q' := by rfl

#check extChartAt

theorem quotient_mkisMDiff [ContMDiffConstSMul I n G M] : ContMDiff I I n (q M G) := by
  rw [contMDiff_iff]
  constructor
  · exact continuous_quotient_mk'
  · rintro x y
    rw [IsOpen.contDiffOn_iff]
    · intro a ha
      have hq : IsLocalHomeomorph (q M G) := by
        exact isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul
      rw [show extChartAt I y = (chartAt H y).extend I from rfl]
      rw [show chartAt H y
        = hq.localInverseAt (Quotient.out y) ≫ₕ chartAt H (Quotient.out y) from rfl]


      sorry
    · sorry
