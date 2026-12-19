import ZilberPink.ThermalFrobenius
import ZilberPink.ThermalPivots

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

namespace Matrices

variable {q d l p : ℕ}
abbrev Index (q d : ℕ) := Fin q × Fin d
abbrev Mat (q d l : ℕ) := Matrix (Index q d) (Index l d) ℂ
abbrev MatPower (q d l p : ℕ) := Matrix (Fin p → Index q d) (Fin p → Index l d) ℂ

/-- All synchronized flag legs are encoded by the one column label. -/
def projection (x : Counts p l) (T : MatPower q d l p) : MatPower q d l p :=
  fun i j => if count (fun k => (j k).1) = x then T i j else 0

def sector (T : Mat q d l) (x : Counts p l) := projection x (power T p)

def score (s : Fin l → ℝ) (x : Counts p l) : ℝ := ∑ i, (x i).val * s i

def scored (T : Mat q d l) (s : Fin l → ℝ) (τ : ℝ) : Mat q d l :=
  fun i j => (Real.exp (s j.1 / τ):ℂ) * T i j

theorem score_count (s : Fin l → ℝ) (v : Word p l) : score s (count v) = ∑ i, s (v i) := by
  unfold score count
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_fiberwise' Finset.univ v s

theorem sector_scored (T : Mat q d l) (s : Fin l → ℝ) (τ : ℝ) (x : Counts p l) :
    sector (scored T s τ) x = (Real.exp (score s x / τ):ℂ) • sector T x := by
  ext i j
  simp only [sector,projection,Matrix.smul_apply,smul_eq_mul]
  by_cases h : count (fun k => (j k).1) = x
  · simp only [if_pos h,power,scored,Finset.prod_mul_distrib]
    rw [← h,score_count,Finset.sum_div,Real.exp_sum,Complex.ofReal_prod]
  · simp only [if_neg h,mul_zero]

theorem sector_scored_ne (T : Mat q d l) (s : Fin l → ℝ) (τ : ℝ) (x : Counts p l) :
    sector (scored T s τ) x ≠ 0 ↔ sector T x ≠ 0 := by
  rw [sector_scored]
  simp

theorem sector_map (T : Mat q d l) (σ : ℂ ≃+* ℂ) (x : Counts p l) :
    sector (T.map σ) x = (sector T x).map σ := by
  ext i j
  simp [sector,projection,power,apply_ite σ]

theorem sector_map_ne (T : Mat q d l) (σ : ℂ ≃+* ℂ) (x : Counts p l) :
    sector (T.map σ) x ≠ 0 ↔ sector T x ≠ 0 := by
  rw [sector_map]
  have he : (sector T x).map σ = 0 ↔ sector T x = 0 := by
    constructor
    · intro h
      ext i j
      exact σ.injective (by simpa using congrArg (fun M => M i j) h)
    · intro h
      ext i j
      simp [h]
  exact not_congr he

theorem power_decomposition (T : Mat q d l) (p : ℕ) :
    ∑ x : Counts p l, sector T x = power T p := by
  ext i j
  simp [Matrix.sum_apply,sector,projection]

theorem sector_logF {T : Mat q d l} {b : ℝ} (hq : 0 < q) (hd : 0 < d)
    (h : ∀ v, ∑ i, ‖T.mulVec v i‖^2 ≤ (Real.exp b)^2 * ∑ j, ‖v j‖^2)
    (x : Counts p l) (hn : sector T x ≠ 0) :
    Real.log (frobenius (sector T x)) ≤ p*((Real.log d+Real.log q)/2+b) := by
  letI : Nonempty (Index q d) := ⟨⟨⟨0,hq⟩,⟨0,hd⟩⟩⟩
  have he (i j) : ‖sector T x i j‖ ≤ ‖power T p i j‖ := by
    unfold sector projection
    split <;> simp
  have ht := log_frobenius_power T h he hn
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),add_comm (Real.log q)] at ht
  exact ht

theorem sector_finite {T : Mat q d l} {b : ℝ} (F : ℂ →*₀ ℝ)
    (hf : ∀ i j, 0 ≤ F (T i j) ∧ F (T i j) ≤ Real.exp b)
    (x : Counts p l) (i j) : F (sector T x i j) ≤ Real.exp (p*b) := by
  unfold sector projection power
  split
  · rw [map_prod,Real.exp_nat_mul]
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun k _ => (hf (i k) (j k)).1)
      (fun k _ => (hf (i k) (j k)).2)
  · simp only [map_zero]
    exact (Real.exp_pos _).le

end Matrices
end
end ZilberPink.Thermal
