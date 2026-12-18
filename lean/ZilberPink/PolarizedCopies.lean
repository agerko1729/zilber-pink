import ZilberPink.ComplexGerms
import ZilberPink.CopyOrbit
import ZilberPink.DetectorAnalytic
import ZilberPink.FilteredDetector
import ZilberPink.IntegralFlags
import ZilberPink.LocalTensors

/-!
# Equations for one integral tensor orbit near a polarized flag

Near a filtration admitting a polarized splitting, a single
finite list suffices to test an integral isometry orbit. The
frame under test may vary holomorphically on an ambient
domain larger than the locus where a polarized splitting exists.
-/

namespace ZilberPink.Coordinates.Tensor

open ComplexGerms Filter Set
open scoped ComplexOrder Topology

variable {r m k n : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q P R : Matrix (Fin r) (Fin r) ℚ}
    {B D : Mat r} {v : Word r m k → ℂ}

/-- Transport the orbit test to a different lattice. -/
theorem balanced_copy_iff_of_isometry (hB : B.det ≠ 0) (hD : D.det ≠ 0)
    (e : RationalChange r) (hi : e.integral)
    (hp : ∀ z t, pairing R (e.l.mulVec z) (e.l.mulVec t) = pairing P z t)
    (he : ∀ p, e.l.mulVec '' piece a B p = piece a D p) :
    (∃ u ∈ copies Q P v, Balanced w a B u) ↔ (∃ u ∈ copies Q R v, Balanced w a D u) := by
  constructor
  · rintro ⟨u, hu, hb⟩
    refine ⟨(rho m k e.l).mulVec u, copy_trans hu (copy_symm ?_), hb.change e hB hD he⟩
    refine ⟨e, hi, hp, ?_⟩
    rw [Matrix.mulVec_mulVec, ← rho_mul, e.vl, rho_one, Matrix.one_mulVec]
  · rintro ⟨u, hu, hb⟩
    exact ⟨(rho m k e.v).mulVec u, copy_trans hu ⟨e, hi, hp, rfl⟩,
      hb.change e.reverse hD hB (fun p => e.reverse_image (he p))⟩

/-- Uniform finiteness near the filtration frame, independently
of the choice of splitting frames. -/
theorem finite_balanced_near_frame (hB : B ∈ polarizedFrames w a P) (m k : ℕ) (c : ℝ) :
    ∃ F : Finset (Word r m k → ℂ), ∀ᶠ D in 𝓝 B, ∀ H, Polarized w a P H →
      (∀ p, step a D p = step a H p) → ∀ u, IntegralVec u → Balanced w a H u →
        (pair m k P u u).re ≤ c → u ∈ F := by
  obtain ⟨A, ha, hp, hA⟩ := exists_continuous_weilForm hB
  have hc (i j : Word r m k) : Continuous (fun S : Mat r => rho m k S i j) := by
    apply continuousOn_univ.mp
    exact rho_continuousOn m k (fun u t => ((continuous_apply t).comp (continuous_apply u)).continuousOn) i j
  obtain ⟨F, _, hF⟩ := MetricCompact.finite_integral_near (A := fun D => rho m k (A D)) (S := univ)
    (fun i j => ((hc i j).continuousAt.comp ha).continuousWithinAt) (rho_posDef m k hp) c
  rw [nhdsWithin_univ] at hF
  refine ⟨F, ?_⟩
  filter_upwards [hA, hF] with D hD hF' H hH he u hu hb hbound
  apply hF' u hu
  change (dotProduct (star u) ((rho m k (A D)).mulVec u)).re ≤ c
  rw [hD H hH he, weilForm, rho_mul, ← Matrix.mulVec_mulVec, hb.weil_fixed hH.basis, hu.real,
    rho_transpose, Matrix.dotProduct_transpose_mulVec]
  exact hbound

/-- At points where a polarized splitting describes the given
holomorphic filtration, the existence of a balanced copy agrees
locally with a finite system of analytic equations. -/
theorem exists_copy_equations {b : Vec n} {F : Vec n → Mat r}
    (ha : ∀ i j, AnalyticAt ℂ (fun z => F z i j) b) (hp : F b ∈ polarizedFrames w a P)
    (Q : Matrix (Fin r) (Fin r) ℚ) (hv : IntegralVec v) :
    ∃ S : Set (Vec n), ZerosAt S b ∧ ∀ᶠ z in 𝓝 b, ∀ H, Polarized w a P H →
      (∀ p, step a (F z) p = step a H p) →
      (z ∈ S ↔ ∃ u ∈ copies Q P v, Balanced w a H u) := by
  classical
  have hc : ContinuousAt F b :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (ha i j).continuousAt
  obtain ⟨U, hU⟩ := finite_balanced_near_frame hp m k (pair m k Q v v).re
  let T := U.filter (· ∈ copies Q P v)
  let A (u : Word r m k → ℂ) :=
    {z | ∀ s, weight w a s < 0 → (rho m k (F z)⁻¹).mulVec u s = 0}
  have hz (u : Word r m k → ℂ) : ZerosAt (A u) b := by
    let f := fun s z => (rho m k (F z)⁻¹).mulVec u s
    let I := Finset.univ.filter (fun s : Word r m k => weight w a s < 0)
    refine ⟨I.image f, ?_, Eventually.of_forall fun _ => ?_⟩
    · intro g hg
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hg
      exact rho_inv_mulVec_analyticAt _ _ ha hp.1 u s
    · simp only [A, mem_setOf_eq, Finset.forall_mem_image, f, I, Finset.mem_filter,
        Finset.mem_univ, true_and]
  refine ⟨⋃ u ∈ T, A u, ZerosAt.biUnion T A (fun u _ => hz u), ?_⟩
  have hd : ∀ᶠ z in 𝓝 b, (F z).det ≠ 0 := (continuous_id.matrix_det.continuousAt.comp hc).eventually_ne hp.1
  filter_upwards [hc.eventually hU, hd] with z hfin hd' H hH he
  have hiff (u) (hu : u ∈ copies Q P v) : Balanced w a H u ↔ z ∈ A u :=
    weight_zero_iff_filtered hH (integral_of_copy hv hu).real hd' he
  constructor
  · intro h
    obtain ⟨u, hu, hz'⟩ := mem_iUnion₂.mp h
    have hu' := (Finset.mem_filter.mp hu).2
    exact ⟨u, hu', (hiff u hu').mpr hz'⟩
  · rintro ⟨u, hu, hb⟩
    have hu' := hfin H hH he u (integral_of_copy hv hu) hb (congrArg Complex.re (pair_of_copy hu)).le
    exact mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨hu', hu⟩, (hiff u hu).mp hb⟩

end ZilberPink.Coordinates.Tensor
