import ZilberPink.MeasuredBandVolume
import ZilberPink.MeasuredPolynomialHull
import ZilberPink.MeasuredMinorBound
import ZilberPink.UniformDetector

/-!
# A bounded line detector from the measured polynomial lattice

Use the transpose of the coordinate columns of the
padded tensor entries. Its maximal minors detect the
group when the tested degree suffices to define it.
-/

namespace ZilberPink.Coordinates.Jets

open Tensor Module Set MvPolynomial
noncomputable section

variable {r : ℕ} (G : Set (Mat r)) (d : ℕ)
local notation "I" => Slot r d × Slot r d

open DyadicOrbit DyadicOrbit.MatrixRows
variable {G d}

private theorem detects_hull (hG : RationalGroup G) (hd : BoundedEquations G d) (T : Mat r) :
    T ∈ G ↔ T.det ≠ 0 ∧ ∀ X ∈ hull d G, act d T * X ∈ hull d G := by
  refine ⟨fun ht => ⟨hG.det_ne ht,fun _ hx => invariant d G hG ht hx⟩,?_⟩
  rintro ⟨ht,h⟩
  have hT : act d T ∈ hull d G := by simpa only [act_one,mul_one] using h _ (act_mem d G hG.one_mem)
  obtain ⟨F,hf,he⟩ := hd
  rw [he]
  refine ⟨ht,fun f hmem => ?_⟩
  obtain ⟨L,hL⟩ := linear_eval_of_degree f d (hf f hmem)
  have hk : hull d G ≤ L.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨S,hs,rfl⟩
    change L (act d S) = 0
    rw [hL]
    exact (he ▸ hs).2 f hmem
  rw [← hL]
  exact hk hT

variable {b : PolynomialBasis G d} {e : PolynomialGauge G d} {k C : ℝ}
local notation "q" => finrank ℂ (groupPolynomials G d)

theorem detector_of_log_volume (hG : RationalGroup G) (hd : BoundedEquations G d)
    (hk : 1 < k) (hb : Submodule.span ℤ (range b) = integralPolynomials G d)
    (hm : ∀ i, ‖e (monomialOn G d i)‖ ≤ k^C) (hV : -(3*C*q) ≤ quotientLogVolume b e k) :
    ∃ D : LineDetector G, D.m = d ∧ D.k = q ∧ q ≤ Fintype.card I ∧ ∀ s, ‖D.v s‖ ≤ k^(4*C*q) := by
  let A := hullMatrix G d b
  have hi := hullMatrix_integral G d b hb
  have ha := hullMatrix_independent G d b
  have he := hullMatrix_span G d b
  have hq : q ≤ Fintype.card I := by
    simpa only [Fintype.card_fin,Module.finrank_pi] using ha.fintype_card_le_finrank
  refine ⟨⟨d,q,Plucker.minors A,Plucker.minors_lift (Int.castRingHom ℂ) hi,
    Plucker.minors_ne_zero ha,?_⟩,rfl,rfl,hq,?_⟩
  · intro T
    exact (detects_hull hG hd T).trans (and_congr_right fun ht => (line_iff_preserves_hull ha he T ht).symm)
  intro s
  change ‖Plucker.minors (hullMatrix G d b) s‖ ≤ _
  rw [hullMatrix_minor]
  apply minor_bound_of_log_volume (EuclideanSpace.basisFun (Fin q) ℂ) b e hk hV
  intro i
  rcases slotOn_cases G d (s i) with h | ⟨j,h⟩
  · rw [Function.comp_apply,h,map_zero,norm_zero]; positivity
  rw [Function.comp_apply,h]
  exact hm j

theorem HasMeasuredBands.detector {t n : ℕ} {a : Fin r → ℤ} {B : Mat r} {φ : Vec t → Mat r} {η : ℝ}
    (h : HasMeasuredBands G a B φ d n b e k C η)
    (hG : RationalGroup G) (hd : BoundedEquations G d) (hB : B.det ≠ 0)
    (hk : 1 < k) (hη : 0 ≤ η) (hC : (radius a:ℝ) ≤ C)
    (hb : Submodule.span ℤ (range b) = integralPolynomials G d)
    (hm : ∀ i, ‖e (monomialOn G d i)‖ ≤ k^(C*d)) :
    ∃ D : LineDetector G, D.m = d ∧ D.k ≤ Fintype.card I ∧ ∀ s, ‖D.v s‖ ≤ k^(4*C*d*Fintype.card I) := by
  obtain ⟨D,hd',he,hq,hv⟩ := detector_of_log_volume hG hd hk hb hm
    (by simpa only [mul_assoc] using h.volume_ge hB hk hη hC)
  have hc : 0 ≤ C := (Nat.cast_nonneg _).trans hC
  refine ⟨D,hd',he.le.trans hq,fun s => (hv s).trans ?_⟩
  rw [← mul_assoc 4 C]
  exact Real.rpow_le_rpow_of_exponent_le hk.le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) (by positivity))

end
end ZilberPink.Coordinates.Jets
