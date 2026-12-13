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

  /-checking differentiability pointwise-/
  rw [contMDiff_iff]
  constructor
  · exact continuous_quotient_mk'
  · rintro x y a ⟨hax, hay⟩

    /- unfold the Definition of the chart of the Quotient Manifold -/
    rw [show extChartAt I y = (chartAt H y).extend I from rfl]
    have hq : IsLocalHomeomorph (q M G) := by
      exact isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul
    rw [show chartAt H y =
    hq.localInverseAt (Quotient.out y) ≫ₕ chartAt H (Quotient.out y) from rfl]
    simp only [OpenPartialHomeomorph.extend, OpenPartialHomeomorph.trans_toPartialEquiv,
      PartialEquiv.coe_trans]

    /- On the target the localinverse is actually the inverse of `q` -/
    have hcancel (z : M)
    (hz : z ∈ (hq.localInverseAt (Quotient.out y)).target) :
    (hq.localInverseAt (Quotient.out y)).toPartialEquiv (q M G z) = z := by
      simpa only [OpenPartialHomeomorph.coe_toPartialEquiv, hq.localInverseAt_symm] using
        (hq.localInverseAt (Quotient.out y)).right_inv hz

    /- We can find a `g ∈ G` which moves `a` into the target of the localinverse -/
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

    /- `U` is the preimage under the scalar multiplication of the open set to which
    `extChartAt I x).symm a` belongs -/
    let U := (extChartAt I x).symm⁻¹' ((g⁻¹ • ·)'' (hq.localInverseAt (Quotient.out y)).target
      ∩ (extChartAt I x).source) ∩ ((extChartAt I x).target ∩
      ↑(extChartAt I x).symm ⁻¹' q M G ⁻¹' (extChartAt I y).source)
    have hUg : ∀ (v : U), g • ((extChartAt I x).symm v)
      ∈ (hq.localInverseAt (Quotient.out y)).target := by
      intro v
      obtain ⟨z, hz, hzv⟩ := v.property.1.1
      rw [← hzv, smul_inv_smul]
      exact hz
    have hUa : (a ∈ U) := by
      constructor
      · constructor
        · refine ⟨g • ((extChartAt I x).symm a), ?_, ?_⟩
          · exact hg
          · exact inv_smul_smul g ((extChartAt I x).symm a)
        · exact (extChartAt I x).map_target hax
      · constructor
        · exact hax
        · exact hay
    have hU_open : U ∈
    nhdsWithin a ((extChartAt I x).target ∩
    ↑(extChartAt I x).symm ⁻¹' q M G ⁻¹' (extChartAt I y).source) := by
      let W : Set M :=
        (g⁻¹ • ·) '' (hq.localInverseAt (Quotient.out y)).target
          ∩ (extChartAt I x).source
      have hW_open : IsOpen W := by
        apply IsOpen.inter
        · exact isOpenMap_smul g⁻¹ _ (hq.localInverseAt (Quotient.out y)).open_target
        · exact isOpen_extChartAt_source x
      have haW : (extChartAt I x).symm a ∈ W := hUa.1
      have hW_nhds : W ∈ nhds ((extChartAt I x).symm a) :=
        hW_open.mem_nhds haW
      have hsymm : ContinuousAt (extChartAt I x).symm a :=
        continuousAt_extChartAt_symm'' hax
      have hpre : (extChartAt I x).symm ⁻¹' W ∈ nhds a :=
        hsymm.preimage_mem_nhds hW_nhds
      apply Filter.inter_mem
      · exact mem_nhdsWithin_of_mem_nhds hpre
      · exact self_mem_nhdsWithin

    /- On `U` the quotient map is the same as the coordinate change of multiplying with `g` -/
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

        have hgs := hUg ⟨s, hsx, hsy⟩
        change g • ((chartAt H x).symm (I.symm s))
          ∈ (hq.localInverseAt (Quotient.out y)).target at hgs
        have hq_smul : q M G (g • ((chartAt H x).symm (I.symm s))) =
            q M G ((chartAt H x).symm (I.symm s)) :=
          quotient_smul_eq
        have hc := hcancel _ hgs
        simp only [OpenPartialHomeomorph.coe_toPartialEquiv] at hc
        rw [← hq_smul, hc]

    /- Restricting to the smaller domain `U` -/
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

    /- replacing the quotient map with the scalar multiplication with `g` -/
    apply ContDiffWithinAt.congr
      (f := (extChartAt I (Quotient.out y) ∘ (g • ·) ∘ (extChartAt I x).symm))
    · have hgContMDiff : ContMDiff I I n (fun x : M ↦ g • x) :=
        ContMDiffConstSMul.contMDiff_const_smul g
      have hgContMDiffAt : ContMDiffAt I I n (fun x : M ↦ g • x) ((extChartAt I x).symm a) :=
        ContMDiff.contMDiffAt hgContMDiff

      have hsource : (extChartAt I x).symm a ∈ (chartAt H x).source := by
        simpa only [extChartAt_source] using (extChartAt I x).map_target hax
      have himage : g • ((extChartAt I x).symm a)
          ∈ (chartAt H (Quotient.out y)).source := by
        have hay' := hay
        rw [extChartAt_source] at hay'
        change q M G ((extChartAt I x).symm a) ∈
          ((hq.localInverseAt (Quotient.out y)) ≫ₕ
            chartAt H (Quotient.out y)).source at hay'
        rw [OpenPartialHomeomorph.trans_source] at hay'
        have hlocal := hcancel _ hg
        have hq_smul : q M G (g • ((extChartAt I x).symm a)) =
            q M G ((extChartAt I x).symm a) := quotient_smul_eq
        rw [hq_smul] at hlocal
        have hmem := hay'.2
        change (hq.localInverseAt (Quotient.out y)).toPartialEquiv
          (q M G ((extChartAt I x).symm a)) ∈
          (chartAt H (Quotient.out y)).source at hmem
        rwa [hlocal] at hmem
      have hcoord :=
        ((contMDiffAt_iff_of_mem_source hsource himage).mp hgContMDiffAt).2
      rw [(extChartAt I x).right_inv hax] at hcoord
      exact hcoord.mono fun s hs ↦ extChartAt_target_subset_range x hs.2.1
    · assumption
    · apply h_quot_onChart_Eq_smul_withinAt
      assumption
