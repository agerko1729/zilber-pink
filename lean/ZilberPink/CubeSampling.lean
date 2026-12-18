import ZilberPink.IntervalSampling
import Mathlib.Order.Fin.Tuple

/-!
# Sampling along coordinate lines in the unit cube

Each excluded set is measurable when the function and its
directional derivative are continuous on the cube. Integrating
over the remaining coordinates preserves the one-dimensional
estimate because the transverse cube has volume one.
-/

namespace ZilberPink.Sampling

open Set MeasureTheory
open scoped ENNReal

def cube (n : ℕ) : Set (Fin n → ℝ) := Icc 0 1

@[simp] theorem volume_cube_eq_one (n : ℕ) : volume (cube n) = 1 := by
  simp [cube, Real.volume_Icc_pi]

variable {n : ℕ}

@[simp] theorem insertNth_mem_cube (i : Fin (n + 1)) (x : ℝ) (z : Fin n → ℝ) :
    i.insertNth x z ∈ cube (n + 1) ↔ x ∈ Icc 0 1 ∧ z ∈ cube n :=
  Fin.insertNth_mem_Icc

/-- A uniform bound for sections in any coordinate direction
bounds the volume of a measurable subset of the unit cube. -/
theorem volume_cube_le_of_slices (i : Fin (n + 1)) {S : Set (Fin (n + 1) → ℝ)}
    (hm : MeasurableSet S) (hs : S ⊆ cube (n + 1)) {C : ℝ≥0∞}
    (hb : ∀ z ∈ cube n, volume {x : ℝ | i.insertNth x z ∈ S} ≤ C) :
    volume S ≤ C := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm _
  rw [← he.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hm.preimage e.measurable)]
  calc
    _ ≤ ∫⁻ z, (cube n).indicator (fun _ => C) z := by
      apply lintegral_mono
      intro z
      change volume {x : ℝ | i.insertNth x z ∈ S} ≤ (cube n).indicator (fun _ => C) z
      by_cases hz : z ∈ cube n
      · rw [indicator_of_mem hz]
        exact hb z hz
      · have h : {x : ℝ | i.insertNth x z ∈ S} = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          exact fun x hx => hz ((insertNth_mem_cube i x z).mp (hs hx)).2
        rw [h, measure_empty]
        exact bot_le
    _ = C := by
      rw [lintegral_indicator_const (show MeasurableSet (cube n) from measurableSet_Icc),
        volume_cube_eq_one, mul_one]

variable {E : Type*} [NormedAddCommGroup E]

/-- Small values with large derivative in one specified direction. -/
def cubeExcluded (f d : (Fin n → ℝ) → E) (τ δ : ℝ) : Set (Fin n → ℝ) :=
  {x ∈ cube n | ‖f x‖ ≤ τ ∧ δ < ‖d x‖}

theorem measurableSet_cubeExcluded {f d : (Fin n → ℝ) → E}
    (hf : ContinuousOn f (cube n)) (hd : ContinuousOn d (cube n)) (τ δ : ℝ) :
    MeasurableSet (cubeExcluded f d τ δ) := by
  have aux (g : (Fin n → ℝ) → E) (hg : ContinuousOn g (cube n)) (c : ℝ) :
      IsClosed {x ∈ cube n | ‖g x‖ ≤ c} :=
    hg.norm.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := c))
  have he : cubeExcluded f d τ δ = {x ∈ cube n | ‖f x‖ ≤ τ} \ {x ∈ cube n | ‖d x‖ ≤ δ} := by
    ext x
    constructor
    · rintro ⟨hx, h, h'⟩
      exact ⟨⟨hx, h⟩, fun hn => h'.not_ge hn.2⟩
    · rintro ⟨⟨hx, h⟩, h'⟩
      exact ⟨hx, h, lt_of_not_ge fun hn => h' ⟨hx, hn⟩⟩
  rw [he]
  exact (aux f hf τ).measurableSet.diff (aux d hd δ).measurableSet

variable [NormedSpace ℝ E] {f d : (Fin (n + 1) → ℝ) → E} {M τ δ : ℝ}

/-- Integrate the one-dimensional estimate along lines in
coordinate direction `i`. Only derivatives within the interval
and continuity on the cube are required. -/
theorem volume_cube (i : Fin (n + 1)) (hfcont : ContinuousOn f (cube (n + 1)))
    (hdcont : ContinuousOn d (cube (n + 1)))
    (hf : ∀ z ∈ cube n, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun y => f (i.insertNth y z)) (d (i.insertNth x z)) (Icc 0 1) x)
    (hlip : ∀ z ∈ cube n, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖d (i.insertNth y z) - d (i.insertNth x z)‖ ≤ M * |y - x|)
    (hM : 0 ≤ M) (hτ : 0 ≤ τ) (hδ : 0 < δ) :
    volume (cubeExcluded f d τ δ) ≤ ENNReal.ofReal ((2 * M / δ + 1) * (4 * τ / δ)) := by
  apply volume_cube_le_of_slices i (measurableSet_cubeExcluded hfcont hdcont τ δ) (fun _ hx => hx.1)
  intro z hz
  have he : {x : ℝ | i.insertNth x z ∈ cubeExcluded f d τ δ} =
      excluded (fun y => f (i.insertNth y z)) (fun y => d (i.insertNth y z)) 0 1 τ δ := by
    ext x
    simp only [cubeExcluded, excluded, mem_setOf_eq, insertNth_mem_cube, hz, and_true]
  rw [he]
  exact volume_unit (hf z hz) (hlip z hz) hM hτ hδ

end ZilberPink.Sampling
