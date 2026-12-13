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

variable (𝕜 G H) in
theorem quotient_mkisMDiff [ContMDiffConstSMul I n G M] : ContMDiff I I n (q M G) := by
  rename_i hContMDiffConstSMul
  rw [contMDiff_iff]
  constructor
  · exact continuous_quotient_mk'
  · rintro x y a ⟨hax, hay⟩

    rw [show extChartAt I y = (chartAt H y).extend I from rfl]
    have hq : IsLocalHomeomorph (q M G) := by
      exact isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul
    rw [show chartAt H y =
    hq.localInverseAt (Quotient.out y) ≫ₕ chartAt H (Quotient.out y) from rfl]

    simp only [OpenPartialHomeomorph.extend, OpenPartialHomeomorph.trans_toPartialEquiv,
      PartialEquiv.coe_trans]

    have hcancel (z : M)
    (hz : z ∈ (hq.localInverseAt (Quotient.out y)).target) :
    (hq.localInverseAt (Quotient.out y)).toPartialEquiv (q M G z) = z := by
      simpa only [OpenPartialHomeomorph.coe_toPartialEquiv, hq.localInverseAt_symm] using
        (hq.localInverseAt (Quotient.out y)).right_inv hz

    /- obtain a neighborhood
    `U ⊆ (extChartAt I x).symm^(-1)(g^(-1)(hq.localInverseAt (Quotient.out y))).target`
    of `a` such that for all `s ∈ U` we have equlaity.    -/
    obtain ⟨g, hg⟩ : ∃ (g : G), g • ((extChartAt I x).symm a)
      ∈ (hq.localInverseAt (Quotient.out y)).target := by
      have h_ima_y : ⟦((extChartAt I x).symm a)⟧ ∈ (hq.localInverseAt (Quotient.out y)).source := by
        have hay' := hay
        rw [extChartAt_source] at hay'
        change q M G ((extChartAt I x).symm a) ∈
        ((hq.localInverseAt (Quotient.out y)) ≫ₕ
          chartAt H (Quotient.out y)).source at hay'
        rw [OpenPartialHomeomorph.trans_source] at hay'
        exact hay'.1
      exact exists_smul_mem_localInverseAt_target h_ima_y

    let U := (extChartAt I x).symm⁻¹' ((g⁻¹ • ·)'' (hq.localInverseAt (Quotient.out y)).target
      ∩ (extChartAt I x).source) ∩ ((extChartAt I x).target ∩
      ↑(extChartAt I x).symm ⁻¹' q M G ⁻¹' (extChartAt I y).source)
    have hUg : ∀ (v : U), g • ((extChartAt I x).symm v)
      ∈ (hq.localInverseAt (Quotient.out y)).target := by sorry
    have hUa : (a ∈ U) := by sorry
    have hU_open : U ∈
    nhdsWithin a ((extChartAt I x).target ∩
    ↑(extChartAt I x).symm ⁻¹' q M G ⁻¹' (extChartAt I y).source) := by sorry

    have h_quot_onChart_Eq_smul_withinAt : Set.EqOn ((extChartAt I (Quotient.out y)) ∘
      (hq.localInverseAt (Quotient.out y)).toPartialEquiv ∘ q M G ∘ (extChartAt I x).symm)

      (extChartAt I (Quotient.out y) ∘ (g • ·) ∘ (extChartAt I x).symm)

      U
      := by
        rintro s ⟨hsx, hsy⟩
        simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
          ModelWithCorners.toPartialEquiv_coe, PartialHomeomorph.toFun_eq_coe,
          OpenPartialHomeomorph.coe_toPartialHomeomorph, PartialEquiv.coe_trans_symm,
          PartialHomeomorph.coe_toPartialEquiv_symm,
          OpenPartialHomeomorph.coe_toPartialHomeomorph_symm,
          ModelWithCorners.toPartialEquiv_coe_symm, Function.comp_apply]

        sorry
    apply (contDiffWithinAt_inter' hU_open).mp
    have hU_simp : U = ((extChartAt I x).target ∩
      ↑(extChartAt I x).symm ⁻¹' q M G ⁻¹' (extChartAt I y).source ∩ U) := by
      rw [show
          U =
            (extChartAt I x).symm ⁻¹'
                ((fun x ↦ g⁻¹ • x) '' (hq.localInverseAt (Quotient.out y)).target ∩
                  (extChartAt I x).source) ∩
              ((extChartAt I x).target ∩
                ↑(extChartAt I x).symm ⁻¹' q M G ⁻¹' (extChartAt I y).source)
          from rfl]
      simp only [Set.inter_comm, Set.inter_left_comm,
      Set.inter_self]
      simp only [← Set.inter_assoc, Set.inter_self]

    rw  [← hU_simp]

    apply ContDiffWithinAt.congr
      (f := (extChartAt I (Quotient.out y) ∘ (g • ·) ∘ (extChartAt I x).symm))
    ·
      have hgContMDiff : ContMDiff I I n (fun x : M ↦ g • x) :=
        ContMDiffConstSMul.contMDiff_const_smul g
      have hgContMDiffAt : ContMDiffAt I I n (fun x : M ↦ g • x) ((extChartAt I x).symm a) :=
        ContMDiff.contMDiffAt hgContMDiff

      replace hgContMDiffAt := (contMDiffAt_iff.mp hgContMDiffAt).2

      sorry
    · assumption
    · apply h_quot_onChart_Eq_smul_withinAt
      assumption
