import Mathlib.NumberTheory.Real.Irrational
import ZilberPink.Constant
import ZilberPink.LieInclusion
import ZilberPink.RationalLieSpace

/-!
# A constant weight-one splitting with an algebraic flag

The first Hodge line has slope `√2 + i`. An integral matrix
preserving it must have vanishing upper right entry. A rational
Lie algebra containing the Hodge grading therefore has some
direction that moves the line.
-/

namespace ZilberPink.Coordinates.AlgebraicSlope

noncomputable section

def τ : ℂ := (Real.sqrt 2 : ℝ) + Complex.I
def a : Fin 2 → ℤ := ![1, 0]
def B : Mat 2 := !![1, 1; τ, star τ]
def Q : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]

theorem algebraic : IsAlgebraic ℚ τ := by
  have hx : IsAlgebraic ℚ (Real.sqrt 2 : ℂ) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    simpa using isAlgebraic_nat (R := ℚ) (A := ℂ) 2
  have hy : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg
  exact hx.add hy

private theorem first (v : Vec 2) : v ∈ piece a B 1 ↔ v 1 = τ * v 0 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hz := hu 1 (by simp [a])
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz]
  · intro hv
    refine ⟨![v 0, 0], ?_, ?_⟩
    · intro i hi
      fin_cases i <;> simp [a] at hi ⊢
    · funext i
      fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv]

private theorem second (v : Vec 2) : v ∈ piece a B 0 ↔ v 1 = star τ * v 0 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hz := hu 0 (by simp [a])
    simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz]
  · intro hv
    refine ⟨![0, v 0], ?_, ?_⟩
    · intro i hi
      fin_cases i <;> simp [a] at hi ⊢
    · funext i
      fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv]

theorem step_one (v : Vec 2) : v ∈ step a B 1 ↔ v 1 = τ * v 0 := by
  have he : {i | 1 ≤ a i} = {i | a i = 1} := by
    ext i
    fin_cases i <;> simp [a]
  rw [step, he]
  exact first v

private theorem piece_cases {p : ℤ} {v : Vec 2} (hv : v ∈ piece a B p) :
    p = 1 ∨ p = 0 ∨ v = 0 := by
  by_cases h₁ : p = 1
  · exact Or.inl h₁
  by_cases h₀ : p = 0
  · exact Or.inr (Or.inl h₀)
  obtain ⟨u, hu, he⟩ := hv
  have hz : u = 0 := by
    funext i
    apply hu
    fin_cases i <;> simpa [a] using Ne.symm (by assumption)
  exact Or.inr (Or.inr (by rw [← he, hz, Matrix.mulVec_zero]))

private theorem alternating (v u : Vec 2) :
    pairing Q v u = v 0 * u 1 - v 1 * u 0 := by
  simp [pairing, Q, Fin.sum_univ_two, sub_eq_add_neg]

private theorem first_ne_zero {v : Vec 2} {z : ℂ} (hv : v 1 = z * v 0) (hn : v ≠ 0) :
    v 0 ≠ 0 := by
  intro h
  apply hn
  funext i
  fin_cases i <;> simp [hv, h]

private theorem pairing_star {v : Vec 2} {z : ℂ} (hv : v 1 = z * v 0) :
    pairing Q v (star v) = (star z - z) * (Complex.normSq (v 0) : ℂ) := by
  rw [alternating, ← Complex.mul_conj]
  simp only [Pi.star_apply, hv, star_mul, Complex.star_def]
  ring

theorem polarized : Polarized 1 a Q B := by
  refine ⟨?_, by norm_num [Q, Matrix.det_fin_two], ?_, ?_, ?_, ?_⟩
  · intro he
    have := congrArg Complex.im he
    norm_num [B, Matrix.det_fin_two, τ, Complex.star_def] at this
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Q]
  · intro p v hv
    rcases piece_cases hv with rfl | rfl | rfl
    · apply (second _).mpr
      simp [Pi.star_apply, (first v).mp hv]
    · apply (first _).mpr
      simp [Pi.star_apply, (second v).mp hv]
    · rw [star_zero]
      exact zero_in_columnSpace _ _
  · intro p q v u hv hu hn
    rw [alternating]
    rcases piece_cases hv with rfl | rfl | rfl
    · rcases piece_cases hu with rfl | rfl | rfl
      · rw [(first v).mp hv, (first u).mp hu]
        ring
      · exact (hn rfl).elim
      · simp
    · rcases piece_cases hu with rfl | rfl | rfl
      · exact (hn rfl).elim
      · rw [(second v).mp hv, (second u).mp hu]
        ring
      · simp
    · simp
  · intro p v hv hn
    rcases piece_cases hv with rfl | rfl | hz
    · have h := (first v).mp hv
      rw [pairing_star h]
      norm_num [τ, Complex.star_def, Complex.mul_re, Complex.mul_im]
      exact first_ne_zero h hn
    · have h := (second v).mp hv
      rw [pairing_star h]
      norm_num [τ, Complex.star_def, Complex.mul_re, Complex.mul_im]
      exact first_ne_zero h hn
    · exact (hn hz).elim

def variation {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n) :
    Variation M 2 := constantVariation M 1 a Q B polarized

private theorem integral_entry {T : Mat 2} (hT : FixedSpan.Integral T)
    (he : T 1 0 + T 1 1 * τ = τ * (T 0 0 + T 0 1 * τ)) : T 0 1 = 0 := by
  choose c hc using hT
  simp only [← hc] at he ⊢
  have h := congrArg Complex.im he
  simp [τ, Complex.mul_re, Complex.mul_im] at h
  by_contra hn
  have hn' : (c 0 1 : ℝ) ≠ 0 := by exact_mod_cast hn
  apply irrational_sqrt_two.ne_rational (c 1 1 - c 0 0) (2 * c 0 1)
  push_cast
  apply (eq_div_iff (mul_ne_zero (by norm_num) hn')).mpr
  linear_combination -h

private theorem grade_entry : grade 1 a B 0 1 ≠ 0 := by
  intro hz
  have h₁ := grade_piece 1 polarized.basis ((first ![1, τ]).mpr (by simp))
  have h₀ := grade_piece 1 polarized.basis ((second ![1, star τ]).mpr (by simp))
  have he := congrFun h₁ 0
  have he' := congrFun h₀ 0
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz] at he he'
  rw [he] at he'
  norm_num at he'

/-- Some Lie direction of the rational point group moves the first line. -/
theorem exists_move : ∃ T ∈ lie (pointGroup 1 a B),
    T 1 0 + T 1 1 * τ ≠ τ * (T 0 0 + T 0 1 * τ) := by
  by_contra! hn
  let K : Submodule ℂ (Mat 2) :=
    { carrier := {T | T 0 1 = 0}
      zero_mem' := rfl
      add_mem' := by
        intro T U hT hU
        change T 0 1 + U 0 1 = 0
        rw [hT, hU, zero_add]
      smul_mem' := by
        intro c T hT
        change c * T 0 1 = 0
        rw [hT, mul_zero] }
  have hG := rational_pointGroup 1 a B polarized.basis
  obtain ⟨n, b, _, hb, hi⟩ := hG.integral_lie_basis
  have hs : lieSpace hG ≤ K := by
    rw [← hb, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hm : b i ∈ lieSpace hG := hb ▸ Submodule.subset_span (Set.mem_range_self i)
    exact integral_entry (hi i) (hn _ hm)
  exact grade_entry (hs (grade_mem_lie 1 a B polarized.basis))

end

end ZilberPink.Coordinates.AlgebraicSlope
