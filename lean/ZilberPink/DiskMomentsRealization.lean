import ZilberPink.DiskMomentsAverage
import ZilberPink.DiskMomentsSupport
import ZilberPink.LineApproxAbsolute
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Simultaneous arithmetic realization as a separate hypothesis

The sets T can be the prescribed sheets in affine coordinates.
The degree in the moment bound is absolute, including the constants.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

open Separation
variable {d q : ℕ} {ι : Type*} {E K F : CoeffField}

def packet (e : E →+* K) (y : Fin q → K) (T : Set (Vec q)) : Set (K →+* ℂ) :=
  {σ | σ.comp e = algebraMap E ℂ ∧ σ ∘ y ∈ T}

def weight {U : Set (Vec d)} (C : Cutoff U) (π : Fin d → Fin q)
    (e : E →+* K) (y : Fin q → K) (T : Set (Vec q)) (σ : K →+* ℂ) : ℝ :=
  (packet e y T).indicator (fun τ => C.f (τ ∘ y ∘ π)) σ

theorem weight_mem {U : Set (Vec d)} (C : Cutoff U) (π : Fin d → Fin q)
    (e : E →+* K) (y : Fin q → K) (T : Set (Vec q)) (σ : K →+* ℂ) :
    weight C π e y T σ ∈ Set.Icc 0 1 := by
  unfold weight
  by_cases h : σ ∈ packet e y T
  · rw [Set.indicator_of_mem h]
    exact C.bound _
  rw [Set.indicator_of_notMem h]
  exact ⟨le_rfl,zero_le_one⟩

theorem mem_of_weight {U : Set (Vec d)} {C : Cutoff U} {π : Fin d → Fin q}
    {e : E →+* K} {y : Fin q → K} {T : Set (Vec q)} {σ : K →+* ℂ} (h : weight C π e y T σ ≠ 0) :
    σ ∈ packet e y T ∧ σ ∘ y ∘ π ∈ U := by
  unfold weight at h
  by_cases he : σ ∈ packet e y T
  · rw [Set.indicator_of_mem he] at h
    exact ⟨he,C.mem h⟩
  exact (h (Set.indicator_of_notMem he _)).elim

theorem weight_le_mass [NumberField K] [NumberField F] {U : Set (Vec d)} (C : Cutoff U)
    (π : Fin d → Fin q) (e : E →+* K) (y : Fin q → K) (T : Set (Vec q)) (φ : K →+* F) :
    avg (weight C π e y T) ≤ LineApprox.mass
      (packet (φ.comp e) (φ ∘ y) {v ∈ T | v ∘ π ∈ U}) := by
  rw [← avg_comp φ]
  refine avg_le_mass (fun σ => (weight_mem _ _ _ _ _ _).2) fun σ h => ?_
  obtain ⟨⟨he,ht⟩,hu⟩ := mem_of_weight h
  exact ⟨he,ht,hu⟩

theorem height_map [NumberField K] [NumberField F] (φ : K →+* F) {x : K} {B : ℝ}
    (h : LineApprox.absoluteHeight x ≤ B) : HeightLE (φ x) ⌈2*B⌉₊ := by
  let N := ⌈2*B⌉₊
  have hN : LineApprox.absoluteHeight (φ x) ≤ (N:ℝ)/2 := by
    rw [LineApprox.absoluteHeight_map]
    linarith [Nat.le_ceil (2*B)]
  have hp : (0:ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have he := (div_le_iff₀ hp).mp hN
  have he' := mul_nonneg (show (0:ℝ) ≤ N*Module.finrank ℚ F by positivity)
    (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])
  exact he.trans (by nlinarith only [he'])

def Realizes (E : CoeffField) (T : ι → Set (Vec q)) (π : Fin d → Fin q) (U : Set (Vec d)) (e : ℕ) : Prop :=
  ∀ (C : Cutoff U) (M ρ : ℝ), Positive (sym C.f) M ρ → ∀ δ : ℝ, 0 < δ →
    ∃ (K : CoeffField) (_ : NumberField K) (f : E →+* K) (y : Fin q → K),
      (∀ i : Fin d, LineApprox.absoluteHeight (y (π i)) ≤ M+δ) ∧
      ∀ i, ρ/e - δ ≤ avg (weight C π f y (T i))

end
end ZilberPink.Precision.DiskMoments
