import ZilberPink.IncidenceRecovery
import ZilberPink.NorthcottBound
import ZilberPink.NumberFieldPolynomial

/-!
# A cost defined by degree and projective coefficient height

For the specified coordinates the cost is minimized over all
incidence polynomials, number fields and complex embeddings. These
polynomials include descriptions other than the classical Chow
form. Comparing the two minima is not necessary for the implication
from an upper bound on a chosen polynomial to an upper bound here.
-/

namespace ZilberPink.Chow

open Set MvPolynomial

variable {P : Type} (T : Presentation P)

/-- A description by an equation of bounded degree over a number
field of bounded degree. The last bound is on the projective height
of the coefficients, in base-two logarithmic units per field degree. -/
def heightBounded (n : ℕ) : Set (Set P) :=
  {Z | ∃ i ∈ Icc 1 T.n, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (σ : K →+* ℂ) (q : MvPolynomial (Fin i × Fin T.n) K),
    Module.finrank ℚ K ≤ n ∧ q.totalDegree ≤ n ∧
    Height.logHeight (coefficients q) ≤ (n : ℝ) * Module.finrank ℚ K * Real.log 2 ∧
    Z = decode T i (map σ q)}

theorem heightBounded_mono : Monotone (heightBounded T) := by
  rintro a b hab Z ⟨i, hi, K, hK, hF, σ, q, hdeg, hd, hh, rfl⟩
  letI := hK
  letI := hF
  refine ⟨i, hi, K, hK, hF, σ, q, hdeg.trans hab, hd.trans hab, hh.trans ?_, rfl⟩
  gcongr

theorem heightBounded_subset (n : ℕ) :
    heightBounded T n ⊆ bounded T (max n (n + (2 * (n * n)) * n)) := by
  rintro _ ⟨i, hi, K, hK, hF, σ, q, hdeg, hd, hh, rfl⟩
  letI := hK
  letI := hF
  exact bounded_of_logHeight T σ q hi hdeg hd hh

theorem heightBounded_finite (n : ℕ) : (heightBounded T n).Finite :=
  (bounded_finite T _).subset (heightBounded_subset T n)

theorem exists_heightBounded_iff {Z : Set P} :
    (∃ n, Z ∈ heightBounded T n) ↔ Z ∈ described T := by
  constructor
  · rintro ⟨n, hn⟩
    exact mem_iUnion.mpr ⟨_, heightBounded_subset T n hn⟩
  · intro hZ
    obtain ⟨k, hk⟩ := mem_iUnion.mp hZ
    obtain ⟨i, hi, f, hf, rfl⟩ := mem_iUnion₂.mp hk
    obtain ⟨K, hK, hF, σ, q, hq⟩ := exists_numberField_polynomial
      ((HeightBox.exists_forms_iff f).mp ⟨k, hf⟩)
    letI := hK
    letI := hF
    have hp : 0 < (Module.finrank ℚ K : ℝ) * Real.log 2 := by
      have h := Module.finrank_pos (R := ℚ) (M := K)
      positivity
    obtain ⟨b, hb⟩ := exists_nat_ge
      (Height.logHeight (coefficients q) / ((Module.finrank ℚ K : ℝ) * Real.log 2))
    let n := max (max (Module.finrank ℚ K) q.totalDegree) b
    refine ⟨n, i, hi, K, hK, hF, σ, q, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), ?_, ?_⟩
    · rw [mul_assoc]
      exact (div_le_iff₀ hp).mp (hb.trans (Nat.cast_le.mpr (le_max_right _ _)))
    · rw [hq]

/-- Zero outside the described class. All size arguments restrict to that class. -/
noncomputable def heightCost (Z : Set P) : ℕ := by
  classical
  exact if h : ∃ n, Z ∈ heightBounded T n then Nat.find h else 0

theorem heightCost_le_iff {Z : Set P} (hz : Z ∈ described T) (n : ℕ) :
    heightCost T Z ≤ n ↔ Z ∈ heightBounded T n := by
  classical
  have h := (exists_heightBounded_iff T).mpr hz
  rw [heightCost, dif_pos h]
  exact ⟨fun hl => heightBounded_mono T hl (Nat.find_spec h), Nat.find_min' h⟩

theorem controls_heightCost (U : Set (Set P)) : Controls T U (heightCost T) :=
  fun n => ⟨_, fun _ hZ h => heightBounded_subset T n ((heightCost_le_iff T hZ.2 n).mp h)⟩

/-- Any cost bounding the degrees and normalized height of a chosen
incidence polynomial for each eligible locus has the required
Northcott property. The base field can depend on the locus. -/
theorem controls_of_polynomial_height {U : Set (Set P)} {B : Set P → ℕ}
    (f : ℕ → ℕ) (hf : Monotone f)
    (h : ∀ Z ∈ U ∩ described T, Z ∈ heightBounded T (f (B Z))) : Controls T U B :=
  fun n => ⟨_, fun Z hz hn => heightBounded_subset T (f n)
    (heightBounded_mono T (hf hn) (h Z hz))⟩

/-- Fixing an arithmetic height makes the remaining logical strength
of the hypothesis explicit. -/
theorem height_estimates_iff {U : Set (Set P)} {a d : Set P → ℤ} (H : Set P → ℕ)
    (hn : 0 < T.n) (ha : ∀ Z ∈ U, 0 ≤ a Z) (hd : ∀ Z ∈ U, 0 ≤ d Z)
    (hu : ∀ Z ∈ U, Z ⊆ T.ambient) :
    Estimates T a d U (heightCost T) H ↔
      (optima (fun Y => a Y - d Y) U).Finite ∧
        ∀ Z ∈ optima (fun Y => a Y - d Y) U, DefinedOverAlgebraics T Z :=
  estimates_iff_finite_defined hn ha hd hu (controls_heightCost T U)

end ZilberPink.Chow
