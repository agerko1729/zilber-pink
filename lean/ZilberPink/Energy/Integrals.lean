import ZilberPink.Energy.Mass
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integral estimates for §3.3

The Laplacian and area measures may be different. Disk and lens averages
use normalized Euclidean area. The Poincaré bound is in mean absolute
deviation form. The hypotheses explicitly include the geometric volume
comparison, local flux inequality, and integration by parts estimate.
-/

namespace ZilberPink.Energy

open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Local flux on a disk where the test is one controls that disk's
Dirichlet integral by the full tested Laplacian mass. -/
theorem disk_integral_le {μ lap : Measure Ω} {s : Set Ω} {E : ℝ} {e gradSq test : Ω → ℝ}
    (hs : MeasurableSet s) (hE : 0 < E)
    (he : ∀ x ∈ s, E / 2 ≤ e x ∧ e x ≤ 4 * E)
    (hg : ∀ x ∈ s, 0 ≤ gradSq x) (hgi : IntegrableOn gradSq s μ)
    (hfi : IntegrableOn (fun x => flux (e x) * gradSq x) s μ)
    (hflux : (∫ x in s, flux (e x) * gradSq x ∂μ) ≤ lap.real s)
    (hti : Integrable test lap) (ht : ∀ x, 0 ≤ test x) (hts : ∀ x ∈ s, test x = 1) :
    weight E * (∫ x in s, gradSq x ∂μ) ≤ ∫ x, test x ∂lap := by
  calc
    _ = ∫ x in s, weight E * gradSq x ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ x in s, flux (e x) * gradSq x ∂μ := by
      refine setIntegral_mono_on (hgi.const_mul _) hfi hs ?_
      intro x hx
      exact mul_le_mul_of_nonneg_right (weight_le_flux hE (he x hx).1 (he x hx).2) (hg x hx)
    _ ≤ lap.real s := hflux
    _ = ∫ x in s, test x ∂lap := by
      rw [setIntegral_congr_fun hs hts, setIntegral_const]
      simp
    _ ≤ _ := setIntegral_le_integral hti (Eventually.of_forall ht)

/-- A normalized mean is within the mean absolute deviation from any center. -/
theorem mean_deviation {ν : Measure Ω} [IsProbabilityMeasure ν] {f : Ω → ℝ}
    (hf : Integrable f ν) (a : ℝ) :
    |(∫ x, f x ∂ν) - a| ≤ ∫ x, |f x - a| ∂ν := by
  have h := abs_integral_le_integral_abs (μ := ν) (f := fun x => f x - a)
  rw [integral_sub hf (integrable_const _)] at h
  simpa using h

theorem mean_oscillation {ν : Measure Ω} [IsProbabilityMeasure ν] {f : Ω → ℝ}
    (hf : Integrable f ν) {a L : ℝ} (hosc : ∀ᵐ x ∂ν, |f x - a| ≤ L) :
    |(∫ x, f x ∂ν) - a| ≤ L := by
  refine (mean_deviation hf _).trans ?_
  have h := integral_mono_ae (hf.sub (integrable_const a)).abs (integrable_const L) hosc
  simpa using h

/-- Compare the lens average with the disk average. The measure domination
is the reciprocal of the lower bound on the lens's relative area. -/
theorem lens_deviation {ν η : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    {f : Ω → ℝ} {R : ℝ} (hR : 0 ≤ R) (hdom : η ≤ ENNReal.ofReal R • ν)
    (hf : Integrable f ν) :
    |(∫ x, f x ∂η) - (∫ x, f x ∂ν)| ≤ R * (∫ x, |f x - (∫ y, f y ∂ν)| ∂ν) := by
  let a := ∫ x, f x ∂ν
  have hf' : Integrable f η := (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hdom
  have hd : Integrable (fun x => |f x - a|) (ENNReal.ofReal R • ν) :=
    (hf.sub (integrable_const a)).abs.smul_measure ENNReal.ofReal_ne_top
  refine (mean_deviation hf' a).trans ?_
  calc
    _ ≤ ∫ x, |f x - a| ∂(ENNReal.ofReal R • ν) :=
      integral_mono_measure hdom (Eventually.of_forall fun _ => abs_nonneg _) hd
    _ = _ := by rw [integral_smul_measure, ENNReal.toReal_ofReal hR, smul_eq_mul]

/-- Integral inputs for a chain on the doubling subarc. `mu` integrates
the Dirichlet energy, `lap` is the Laplacian measure, and `test` is the
product cutoff. `nu` and `lens` are the disk and overlap probability
measures. The oscillation controls the band and both endpoint means. -/
structure MeasuredChain (Ω : Type*) [MeasurableSpace Ω] (E R P : ℝ) where
  last : ℕ
  mu : Measure Ω
  lap : Measure Ω
  test : Ω → ℝ
  e : Ω → ℝ
  gradSq : Ω → ℝ
  disk : ℕ → Set Ω
  centerEnergy : ℕ → ℝ
  nu : ℕ → Measure Ω
  lens : ℕ → Measure Ω
  test_int : Integrable test lap
  test_nn : ∀ x, 0 ≤ test x
  test_one : ∀ i ≤ last, ∀ x ∈ disk i, test x = 1
  measurable : ∀ i ≤ last, MeasurableSet (disk i)
  pos : ∀ i ≤ last, ∀ x ∈ disk i, 0 < e x
  start : centerEnergy 0 = E
  finish : centerEnergy last = 2 * E
  centers : ∀ i ≤ last, E ≤ centerEnergy i ∧ centerEnergy i ≤ 2 * E
  osc : ∀ i ≤ last, ∀ x ∈ disk i, |Real.log (e x) - Real.log (centerEnergy i)| ≤ Real.log 2 / 8
  grad_nn : ∀ x, 0 ≤ gradSq x
  grad_int : ∀ i ≤ last, IntegrableOn gradSq (disk i) mu
  flux_int : ∀ i ≤ last, IntegrableOn (fun x => flux (e x) * gradSq x) (disk i) mu
  flux_bound : ∀ i ≤ last, (∫ x in disk i, flux (e x) * gradSq x ∂mu) ≤ lap.real (disk i)
  prob : ∀ i ≤ last, IsProbabilityMeasure (nu i)
  probLens : ∀ i < last, IsProbabilityMeasure (lens i)
  carried : ∀ i ≤ last, ∀ᵐ x ∂nu i, x ∈ disk i
  avg_int : ∀ i ≤ last, Integrable (fun x => Real.log (e x)) (nu i)
  overlap : ∀ i < last, lens i ≤ ENNReal.ofReal R • nu i ∧
    lens i ≤ ENNReal.ofReal R • nu (i + 1)
  poincare : ∀ i ≤ last,
    (∫ x, |Real.log (e x) - (∫ y, Real.log (e y) ∂nu i)| ∂nu i) ≤
      P * Real.sqrt (∫ x in disk i, gradSq x ∂mu)

/-- Construct the local data used by the lifting criterion from actual
integrals. There is no pairwise disjointness condition. -/
noncomputable def MeasuredChain.chain {E R P : ℝ} (s : MeasuredChain Ω E R P)
    (hE : 0 < E) (hR : 0 ≤ R) : DiskChain E (∫ x, s.test x ∂s.lap) (R * P) := by
  let a := fun i => ∫ x, Real.log (s.e x) ∂s.nu i
  let D := fun i => ∫ x in s.disk i, s.gradSq x ∂s.mu
  have ha (i : ℕ) (hi : i ≤ s.last) : |a i - Real.log (s.centerEnergy i)| ≤ Real.log 2 / 8 := by
    letI := s.prob i hi
    exact mean_oscillation (s.avg_int i hi) ((s.carried i hi).mono (s.osc i hi))
  refine ⟨s.last, a, D, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [s.start] using ha 0 (Nat.zero_le _)
  · simpa only [s.finish] using ha s.last le_rfl
  · intro i _
    exact integral_nonneg s.grad_nn
  · intro i hi
    refine disk_integral_le (s.measurable i hi) hE ?_ (fun x _ => s.grad_nn x)
      (s.grad_int i hi) (s.flux_int i hi) (s.flux_bound i hi)
      s.test_int s.test_nn (s.test_one i hi)
    intro x hx
    exact in_band hE (s.pos i hi x hx) (s.centers i hi).1 (s.centers i hi).2 (s.osc i hi x hx)
  · intro i hi
    letI := s.probLens i hi
    let b := ∫ x, Real.log (s.e x) ∂s.lens i
    have hh (j : ℕ) (hj : j ≤ s.last) (hdom : s.lens i ≤ ENNReal.ofReal R • s.nu j) :
        |b - a j| ≤ R * (P * Real.sqrt (D j)) := by
      letI := s.prob j hj
      exact (lens_deviation hR hdom (s.avg_int j hj)).trans
        (mul_le_mul_of_nonneg_left (s.poincare j hj) hR)
    calc
      _ ≤ |a (i + 1) - b| + |b - a i| := abs_sub_le _ _ _
      _ ≤ R * (P * Real.sqrt (D (i + 1))) + R * (P * Real.sqrt (D i)) := by
        rw [abs_sub_comm (a (i + 1)) b]
        exact add_le_add (hh _ hi (s.overlap i hi).2) (hh _ hi.le (s.overlap i hi).1)
      _ = _ := by ring

end ZilberPink.Energy
