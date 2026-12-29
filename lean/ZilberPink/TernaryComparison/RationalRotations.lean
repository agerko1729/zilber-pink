import ZilberPink.SpinPointRotationGrade
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import ZilberPink.TernaryComparison.Similitudes

/-!
# Conjugacy of rational ternary gradings

## Traces on ternary summands

On each summand the square of the circle grading has trace eight.
If a scalar multiple of the grading has rational entries, the square
of the scalar is rational. Sign changes separate the square classes.
-/

namespace ZilberPink.Coordinates.TernaryComparison
open Matrix Fuchsian.SpinSquare
open private Rotation.sum_indices from ZilberPink.SpinRotateConic
noncomputable section

theorem ternary_grade_trace {a : Fin 3 → ℤ} {Q : Matrix (Fin 3) (Fin 3) ℚ} {F : Mat 3}
    (hF : Polarized 0 a Q F) (hs : Shape a) :
    (grade 0 a F * grade 0 a F).trace = 8 := by
  let X := diagonal (fun j => ((2 * a j - 0 : ℤ) : ℂ))
  have h := isUnit_iff_ne_zero.mpr hF.basis
  have he : grade 0 a F * grade 0 a F = F * (X * X) * F⁻¹ := by
    simp only [grade, X, mul_assoc, nonsing_inv_mul_cancel_left _ _ h]
  obtain ⟨J⟩ := Rotation.exists_indices hF hs
  rw [he, trace_mul_comm, nonsing_inv_mul_cancel_left _ _ h]
  unfold X
  rw [diagonal_mul_diagonal, trace_diagonal, Rotation.sum_indices J]
  norm_num [J.hi, J.hj, J.hk]

/-- In a vanishing sum of square roots of rationals, if any two
nonzero rationally proportional terms coincide, all terms vanish. -/
theorem vanishing_radicals {I : Type*} [Fintype I] (u : I → ℂ)
    (hs : ∀ i (σ : ℂ ≃+* ℂ), σ (u i)^2 = (u i)^2)
    (he : ∀ i j, u i ≠ 0 → u j ≠ 0 → (∀ σ : ℂ ≃+* ℂ, σ (u i / u j) = u i / u j) → u i = u j)
    (hz : ∑ i, u i = 0) : ∀ i, u i = 0 := by
  classical
  have aux (s : Finset I) (ht : ∑ i ∈ s, u i = 0) : ∀ i ∈ s, u i = 0 := by
    induction s using Finset.strongInduction with
    | H s ih =>
      intro i hi
      by_contra hn
      have hex : ∃ j ∈ s, u j ≠ 0 ∧ u i ≠ u j := by
        by_contra! hall
        let t := s.filter (fun j => u j ≠ 0)
        have hp : 0 < t.card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
        have hh : ∑ j ∈ t, u i = 0 := by
          rw [Finset.sum_congr rfl (fun j (hj : j ∈ t) =>
            hall j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)]
          exact (Finset.sum_subset (Finset.filter_subset ..) (by simp_all [t])).trans ht
        rw [Finset.sum_const, nsmul_eq_mul] at hh
        exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') hn hh
      obtain ⟨j, hj, hm, hij⟩ := hex
      have hf := mt (he i j hn hm) hij
      push Not at hf
      obtain ⟨σ, hσ⟩ := hf
      let e := σ (u i) / u i
      let t := s.filter (fun k => σ (u k) = e * u k)
      have hit : i ∈ t := Finset.mem_filter.mpr ⟨hi, (div_mul_cancel₀ _ hn).symm⟩
      have hen : e ≠ 0 := div_ne_zero (by simpa using hn) hn
      have hjt : j ∉ t := by
        intro h
        apply hσ
        rw [map_div₀, (Finset.mem_filter.mp hit).2, (Finset.mem_filter.mp h).2, mul_div_mul_left _ _ hen]
      have hl : t ⊂ s := lt_of_le_of_ne (Finset.filter_subset ..) (fun h : t = s => hjt (h.symm ▸ hj))
      have he2 : e^2 = 1 := by rw [show e = _ from rfl, div_pow, hs, div_self (pow_ne_zero _ hn)]
      have hh : (2 * e) * ∑ k ∈ t, u k = 0 := by
        calc
          _ = ∑ k ∈ s, (σ (u k) + e * u k) := by
            rw [Finset.mul_sum, show t = _ from rfl, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro k _
            have heq : σ (u k)^2 = (e * u k)^2 := by rw [hs, mul_pow, he2, one_mul]
            split_ifs with hk
            · rw [hk]; ring
            · rw [(sq_eq_sq_iff_eq_or_eq_neg.mp heq).resolve_left hk, neg_add_cancel]
          _ = 0 := by rw [Finset.sum_add_distrib, ← map_sum, ← Finset.mul_sum, ht, map_zero, mul_zero, add_zero]
      exact hn (ih t hl ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero two_ne_zero hen)) i hit)
  exact fun i => aux _ hz i (Finset.mem_univ _)

end
end ZilberPink.Coordinates.TernaryComparison

/-!
## Conjugacy of rational skew operators in dimension three

Two skew operators for the same nondegenerate symmetric rational
ternary form are isometrically conjugate if the traces of their
squares are equal and nonzero.
-/

namespace ZilberPink.TernaryRotations
open Matrix
noncomputable section

local notation "M" => Matrix (Fin 3) (Fin 3) ℚ
variable {Q X Y Z : M}

def Skew (Q X : M) : Prop := X.transpose * Q = -(Q * X)

private def b (X Y : M) : ℚ := (X * Y).trace / 2

private theorem b_comm (X Y : M) : b X Y = b Y X := by rw [b, b, trace_mul_comm]

private theorem alternating {A : M} (h : A.transpose = -A) :
    A = !![0, A 0 1, A 0 2; -A 0 1, 0, A 1 2; -A 0 2, -A 1 2, 0] := by
  have he (i j : Fin 3) : A j i = -A i j := congrArg (fun U : M => U i j) h
  have hz (i : Fin 3) : A i i = 0 := by linarith [he i i]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hz, he 0 1, he 0 2, he 1 2]

set_option maxHeartbeats 1400000 in
private theorem sandwich {A B : M} (ha : A.transpose = -A) (hb : B.transpose = -B) :
    A * B * A = b A B • A := by
  rw [alternating ha, alternating hb]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b, trace, mul_apply, Fin.sum_univ_three] <;> ring

variable (hu : IsUnit Q.det) (hs : Q.transpose = Q)
include hu hs

omit hu in
private theorem left_alt (hx : Skew Q X) : (Q * X).transpose = -(Q * X) := by
  rw [transpose_mul, hs, hx]

private theorem right_alt (hy : Skew Q Y) : (Y * Q⁻¹).transpose = -(Y * Q⁻¹) := by
  have ht := congrArg (fun T : M => Q⁻¹ * T * Q⁻¹) hy
  rw [transpose_mul, transpose_nonsing_inv, hs]
  dsimp only at ht
  rw [mul_neg, neg_mul, ← mul_assoc Q⁻¹ Q, nonsing_inv_mul _ hu, one_mul,
    mul_assoc, mul_assoc, mul_nonsing_inv _ hu, mul_one] at ht
  exact ht

private theorem skew_sandwich (hx : Skew Q X) (hy : Skew Q Y) : X * Y * X = b X Y • X := by
  have he : b (Q * X) (Y * Q⁻¹) = b X Y := by
    rw [b, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, nonsing_inv_mul _ hu, one_mul, b]
  have h := congrArg (Q⁻¹ * ·) (sandwich (left_alt hs hx) (right_alt hu hs hy))
  dsimp only at h
  rw [he, Matrix.mul_smul] at h
  simpa only [← mul_assoc, nonsing_inv_mul _ hu, one_mul, nonsing_inv_mul_cancel_right _ _ hu] using h

omit hu hs in
private theorem Skew.add (hx : Skew Q X) (hy : Skew Q Y) : Skew Q (X + Y) := by
  rw [Skew, transpose_add, add_mul, hx, hy, mul_add, neg_add]

omit hu hs in
private theorem Skew.sub (hx : Skew Q X) (hy : Skew Q Y) : Skew Q (X - Y) := by
  rw [Skew, transpose_sub, sub_mul, hx, hy, mul_sub, neg_sub_neg, neg_sub]

omit hu hs in
private theorem Skew.scale (hx : Skew Q X) (c : ℚ) : Skew Q (c • X) := by
  rw [Skew, transpose_smul, Matrix.smul_mul, hx, Matrix.mul_smul, smul_neg]

private theorem polarized (hx : Skew Q X) (hy : Skew Q Y) (ht : b X Y = 0) :
    X * X * Y + Y * X * X = b X X • Y := by
  have hb : b (X + Y) X = b X X := by
    rw [b, add_mul, trace_add, add_div, ← b, ← b, b_comm Y, ht, add_zero]
  have h := skew_sandwich hu hs (hx.add hy) hx
  rw [hb, add_mul, add_mul, mul_add, mul_add, skew_sandwich hu hs hx hx,
    skew_sandwich hu hs hy hx, b_comm Y, ht, zero_smul, add_zero, smul_add, add_assoc] at h
  exact add_left_cancel h

private def turn (X : M) := 1 - (2 / b X X) • (X * X)

private theorem turn_sq (hx : Skew Q X) (hn : b X X ≠ 0) : turn X * turn X = 1 := by
  have he : X * X * (X * X) = b X X • (X * X) := by
    rw [← mul_assoc, skew_sandwich hu hs hx hx, Matrix.smul_mul]
  have hk : 2 / b X X * (2 / b X X * b X X) = 2 / b X X + 2 / b X X := by
    rw [div_mul_cancel₀ _ hn, mul_two]
  unfold turn
  rw [sub_mul, one_mul, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul, he,
    smul_smul (2 / b X X) (b X X), smul_smul, hk, add_smul]
  abel

private theorem turn_isometry (hx : Skew Q X) (hn : b X X ≠ 0) :
    (turn X).transpose * Q * turn X = Q := by
  have he : (X * X).transpose * Q = Q * (X * X) := by
    rw [transpose_mul, mul_assoc, hx, mul_neg, ← mul_assoc, hx, neg_mul, neg_neg, mul_assoc]
  have hh : (turn X).transpose * Q = Q * turn X := by
    rw [turn, transpose_sub, transpose_one, transpose_smul, sub_mul, mul_sub, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, he]
  rw [hh, mul_assoc, turn_sq hu hs hx hn, mul_one]

private theorem turn_flip (hx : Skew Q X) (hy : Skew Q Y) (hn : b X X ≠ 0) (ht : b X Y = 0) :
    turn X * Y = -Y * turn X := by
  have h := congrArg ((2 / b X X) • ·) (polarized hu hs hx hy ht)
  dsimp only at h
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hn, two_smul] at h
  rw [turn, sub_mul, neg_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, ← mul_assoc]
  rw [eq_sub_of_add_eq h]
  abel

omit hu hs in
private theorem b_add (X Y Z : M) : b (X + Y) Z = b X Z + b Y Z := by
  simp only [b, add_mul, trace_add, add_div]

omit hu hs in
private theorem b_sub (X Y Z : M) : b (X - Y) Z = b X Z - b Y Z := by
  simp only [b, sub_mul, trace_sub, sub_div]

omit hu hs in
private theorem b_scale (c : ℚ) (X Y : M) : b (c • X) Y = c * b X Y := by
  simp only [b, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_div_assoc]

private theorem orthogonal_nonzero (Y : M) : ∃ X, Skew Q X ∧ X ≠ 0 ∧ b X Y = 0 := by
  let A : M := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
  let B : M := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
  let X := Q⁻¹ * A
  let Z := Q⁻¹ * B
  have h (T : M) (ht : T.transpose = -T) : Skew Q (Q⁻¹ * T) := by
    rw [Skew, transpose_mul, transpose_nonsing_inv, hs, ht, mul_assoc, nonsing_inv_mul _ hu,
      mul_one, ← mul_assoc, mul_nonsing_inv _ hu, one_mul]
  have hx : Skew Q X := h A (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A])
  have hz : Skew Q Z := h B (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [B])
  have ha : Q * X = A := by rw [show X = Q⁻¹ * A from rfl, ← mul_assoc, mul_nonsing_inv _ hu, one_mul]
  have hb : Q * Z = B := by rw [show Z = Q⁻¹ * B from rfl, ← mul_assoc, mul_nonsing_inv _ hu, one_mul]
  by_cases ht : b X Y = 0
  · refine ⟨X, hx, ?_, ht⟩
    intro he
    rw [he, mul_zero] at ha
    simpa [A] using congrArg (fun T : M => T 0 1) ha
  refine ⟨b X Y • Z - b Z Y • X, (hz.scale _).sub (hx.scale _), ?_, ?_⟩
  · intro he
    have he' := congrArg (Q * ·) he
    simp only [mul_zero, mul_sub, Matrix.mul_smul, ha, hb] at he'
    apply ht
    simpa [A, B] using congrArg (fun T : M => T 0 2) he'
  · rw [b_sub, b_scale, b_scale, mul_comm, sub_self]

/-- Trace pairing on the skew operators is nondegenerate. Hence
the orthogonal space to a nonisotropic one contains another. -/
private theorem orthogonal (hy : Skew Q Y) (hn : b Y Y ≠ 0) :
    ∃ X, Skew Q X ∧ b X X ≠ 0 ∧ b X Y = 0 := by
  by_contra! h
  have null (X) (hx : Skew Q X) (he : b X Y = 0) : b X X = 0 := by
    by_contra hc
    exact h X hx hc he
  obtain ⟨X, hx, he, ht⟩ := orthogonal_nonzero hu hs Y
  let Z := (Q * X).transpose * Q
  have hz : Skew Q Z := by
    unfold Skew Z
    rw [transpose_mul, hs, transpose_transpose, left_alt hs hx, neg_mul, mul_neg, neg_neg, mul_assoc]
  let T := Z - (b Z Y / b Y Y) • Y
  have hk : Skew Q T := hz.sub (hy.scale _)
  have hh : b T Y = 0 := by unfold T; rw [b_sub, b_scale, div_mul_cancel₀ _ hn, sub_self]
  have hj := null (X + T) (hx.add hk) (by rw [b_add, ht, hh, zero_add])
  rw [b_add, b_comm X, b_add, b_comm T (X + T), b_add, b_comm X T, null X hx ht, null T hk hh] at hj
  have hd : b T X = 0 := by linarith
  unfold T at hd
  rw [b_sub, b_scale, b_comm Y X, ht, mul_zero, sub_zero] at hd
  have hi : ((Q * X)ᴴ * (Q * X)).trace = 0 := by
    rw [conjTranspose_eq_transpose_of_trivial, ← mul_assoc]
    exact (div_eq_zero_iff.mp hd).resolve_right (by norm_num)
  have hiz : Q * X = 0 := by
    let L := Q * X
    change (Lᴴ * L).trace = 0 at hi
    change L = 0
    have ha : ∑ j, ∑ i, (L i j)^2 = 0 := by
      simpa [trace, mul_apply, pow_two] using hi
    have hp (j) : 0 ≤ ∑ i, (L i j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    ext i j
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp ha j (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (L i j))).mp
      hb i (Finset.mem_univ _))
  have hh' := congrArg (Q⁻¹ * ·) hiz
  apply he
  simpa only [← mul_assoc, nonsing_inv_mul _ hu, one_mul, mul_zero] using hh'

private theorem swap (hx : Skew Q X) (hy : Skew Q Y) (he : b X X = b Y Y)
    (hn : b (X + Y) (X + Y) ≠ 0) :
    ∃ R : M, R.transpose * Q * R = Q ∧ R * X = Y * R := by
  let Z := X + Y
  let R := turn Z
  have ht : b Z (X - Y) = 0 := by
    rw [b_comm, b_sub, b_comm X Z, b_comm Y Z, show Z = X + Y from rfl, b_add, b_add, b_comm Y X, he]
    ring
  have hc : R * Z = Z * R := by
    unfold R turn
    rw [sub_mul, mul_sub, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
  have hk : R * (X - Y) = -(X - Y) * R := turn_flip hu hs (hx.add hy) (hx.sub hy) hn ht
  refine ⟨R, turn_isometry hu hs (hx.add hy) hn, ?_⟩
  rw [show Z = X + Y from rfl, mul_add, add_mul] at hc
  rw [mul_sub, neg_sub, sub_mul] at hk
  ext i j
  have he₁ := congrArg (fun T : M => T i j) hc
  have he₂ := congrArg (fun T : M => T i j) hk
  simp only [Matrix.add_apply, Matrix.sub_apply] at he₁ he₂
  linarith

/-- Rotate around the sum if it is nonisotropic. In the
remaining case conjugate to `-Y` and reverse `Y` separately. -/
theorem conjugate (hx : Skew Q X) (hy : Skew Q Y)
    (he : (X * X).trace = (Y * Y).trace) (hn : (X * X).trace ≠ 0) :
    ∃ R : M, R.transpose * Q * R = Q ∧ R * X = Y * R := by
  have hb : b X X = b Y Y := by rw [b, b, he]
  have hn' : b X X ≠ 0 := div_ne_zero hn (by norm_num)
  by_cases ht : b (X + Y) (X + Y) = 0
  swap
  · exact swap hu hs hx hy hb ht
  have hd : b (X + -Y) (X + -Y) ≠ 0 := by
    rw [← sub_eq_add_neg, b_sub, b_comm X, b_comm Y (X - Y), b_sub, b_sub]
    rw [b_add, b_comm X, b_comm Y (X + Y), b_add, b_add] at ht
    intro h
    apply hn'
    linarith
  have hY : Skew Q (-Y) := by rw [Skew, transpose_neg, neg_mul, hy, mul_neg]
  obtain ⟨R, hR, hr⟩ := swap hu hs hx hY (by simpa only [b, neg_mul_neg] using hb) hd
  obtain ⟨Z, hz, hp, ho⟩ := orthogonal hu hs hy (hb ▸ hn')
  refine ⟨turn Z * R, ?_, ?_⟩
  · rw [transpose_mul, mul_assoc R.transpose, ← mul_assoc _ _ R, mul_assoc R.transpose,
      turn_isometry hu hs hz hp, hR]
  · rw [mul_assoc, hr, ← mul_assoc, mul_neg, turn_flip hu hs hz hy hp ho]
    simp only [neg_mul, neg_neg, mul_assoc]

end
end ZilberPink.TernaryRotations

/-!
## Rational intertwiners between ternary Hodge structures

Suppose the polarizations are rationally similar. If the same
nonzero scalar makes both circle gradings rational, there is a
rational similitude intertwining the two Hodge structures.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Cross
open Matrix Coordinates
noncomputable section
variable {a b : Fin 3 → ℤ} {Q Q' : Square 3 ℚ} {B C X Y : Mat 3}
local notation "ι" => algebraMap ℚ ℂ

private theorem as_rat (h : ∀ σ : ℂ ≃+* ℂ, X.map σ = X) :
    ∃ A : Square 3 ℚ, A.map ι = X := by
  have he (i j : Fin 3) := rational_of_fixed (fun σ => congrArg (fun T : Mat 3 => T i j) (h σ))
  choose A hA using he
  exact ⟨A, Matrix.ext hA⟩

private theorem rat_conj (hC : Polarized 0 b Q C)
    (hx : ∀ σ : ℂ ≃+* ℂ, X.map σ = X) (hy : ∀ σ : ℂ ≃+* ℂ, Y.map σ = Y)
    (hs : X.transpose * Q.map ι = -(Q.map ι * X))
    (ht : Y.transpose * Q.map ι = -(Q.map ι * Y))
    (he : (X * X).trace = (Y * Y).trace) (hn : (X * X).trace ≠ 0) :
    ∃ R : RationalChange 3, (∀ u v, pairing Q (R.l.mulVec u) (R.l.mulVec v) = pairing Q u v) ∧
      R.l * X = Y * R.l := by
  obtain ⟨A, rfl⟩ := as_rat hx
  obtain ⟨D, rfl⟩ := as_rat hy
  have hi : Function.Injective (fun T : Square 3 ℚ => T.map ι) := by
    intro S T h
    exact Matrix.ext fun i j => (algebraMap ℚ ℂ).injective (congrArg (fun U : Mat 3 => U i j) h)
  have hq : Q.transpose = Q := hi (SpinFull.form_symm hC rfl)
  have hk {T : Square 3 ℚ} (h : (T.map ι).transpose * Q.map ι = -(Q.map ι * T.map ι)) :
      TernaryRotations.Skew Q T := by
    apply hi
    simpa only [Matrix.map_mul, transpose_map, Matrix.map_neg _ (algebraMap ℚ ℂ).map_neg] using h
  have hh (T : Square 3 ℚ) : (T.map ι * T.map ι).trace = (algebraMap ℚ ℂ) (T * T).trace := by
    rw [AddMonoidHom.map_trace, Matrix.map_mul]
  rw [hh, hh] at he
  rw [hh] at hn
  obtain ⟨U, hU, h⟩ := TernaryRotations.conjugate (isUnit_iff_ne_zero.mpr hC.nondegenerate) hq
    (hk hs) (hk ht) ((algebraMap ℚ ℂ).injective he) ((map_ne_zero (algebraMap ℚ ℂ)).mp hn)
  have hi' : (U.map ι).transpose * Q.map ι * U.map ι = Q.map ι := by
    simpa only [Matrix.map_mul, transpose_map] using congrArg (fun T => T.map ι) hU
  have hd : (U.map ι).det ≠ 0 := by
    intro hz
    have h' := congrArg det hi'
    exact (form_det hC) (by simpa [det_mul, hz] using h'.symm)
  obtain ⟨R, hR⟩ := RankZeroTorus.rationalChange_of_fixed hd (by intro σ; ext; simp)
  refine ⟨R, ?_, ?_⟩
  · rw [hR]
    exact (pairing_isometry_iff _ _ _).mpr hi'
  rw [hR, ← Matrix.map_mul, ← Matrix.map_mul, h]

private theorem weight_of_grade (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hg : X * grade 0 a B = grade 0 b C * X) : WeightZeroMap X a B b C := by
  let T := C⁻¹ * X * B
  have hu := isUnit_iff_ne_zero.mpr hB
  have hv := isUnit_iff_ne_zero.mpr hC
  have hm (i j) (h : T i j ≠ 0) : a j = b i := by
    have he := congrArg (fun U => C⁻¹ * U * B) hg
    simp only [grade, mul_assoc, nonsing_inv_mul _ hu, mul_one, nonsing_inv_mul_cancel_left _ _ hv] at he
    have hh : T * diagonal (fun j => ((2 * a j - 0 : ℤ) : ℂ)) =
        diagonal (fun i => ((2 * b i - 0 : ℤ) : ℂ)) * T := by simpa only [T, mul_assoc] using he
    have hk := congrArg (fun U : Mat 3 => U i j) hh
    simp only [mul_diagonal, diagonal_mul, sub_zero] at hk
    have hz := mul_left_cancel₀ h (hk.trans (mul_comm _ _))
    have := Int.cast_injective (α := ℂ) hz
    omega
  intro z _
  let D (u : Fin 3 → ℤ) := diagonal (fun j => z ^ u j * (star z) ^ (0 - u j))
  have he : T * D a = D b * T := by
    ext i j
    simp only [D, mul_diagonal, diagonal_mul]
    by_cases h : T i j = 0
    · rw [h, mul_zero, zero_mul]
    rw [hm i j h, mul_comm]
  have h := congrArg (fun U => C * U * B⁻¹) he
  simpa only [T, D, torusOperator, mul_assoc, mul_nonsing_inv _ hu, mul_one,
    mul_nonsing_inv_cancel_left _ _ hv] using h

private theorem skew_act (hB : Polarized 0 a Q B) {R : RationalChange 3}
    (hr : Similarity Q Q' R) :
    (R.act (grade 0 a B)).transpose * Q'.map ι = -(Q'.map ι * R.act (grade 0 a B)) := by
  have hF := R.polarized_pushPairing hB
  obtain ⟨d, _, hd⟩ := hr.push
  have he : Q'.map ι = d • (R.pushPairing Q).map ι := by
    ext i j
    have hh := hd (Pi.single i 1) (Pi.single j 1)
    simpa [pairing_eq_dotProduct] using hh
  have hh := Rotation.grade_skew hF
  have ha : R.act (grade 0 a B) = grade 0 a (R.l * B) :=
    R.act_grade 0 hB.basis hF.basis (fun p => (columnSpace_mul ..).symm)
  rw [ha, he, Matrix.mul_smul, Matrix.smul_mul, hh, smul_neg]

/-- The same scalar must make both gradings rational. Similarity of
the forms is a separate rational hypothesis. -/
theorem similarity_of_grades (hB : Polarized 0 a Q B) (hC : Polarized 0 b Q' C)
    (hs : Shape a) (hs' : Shape b) (hr : ∃ R, Similarity Q Q' R)
    {c : ℂ} (hc : c ≠ 0)
    (hi : ∀ σ : ℂ ≃+* ℂ, (c • grade 0 a B).map σ = c • grade 0 a B)
    (hj : ∀ σ : ℂ ≃+* ℂ, (c • grade 0 b C).map σ = c • grade 0 b C) :
    ∃ R : RationalChange 3, Similarity Q Q' R ∧ WeightZeroMap R.l a B b C := by
  obtain ⟨R, hR⟩ := hr
  let X := R.act (grade 0 a B)
  let Y := grade 0 b C
  have hi' (σ : ℂ ≃+* ℂ) : (c • X).map σ = c • X := by
    have hr (P : RationalChange 3) : P.l.map σ = P.l := by
      ext i j
      obtain ⟨q, hq⟩ := P.l_rat i j
      simp [← hq]
    have hh : R.v.map σ = R.v := hr R.reverse
    rw [show c • X = R.l * (c • grade 0 a B) * R.v by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl,
      Matrix.map_mul, Matrix.map_mul, hi, hr, hh]
  have hk (T : Mat 3) (h : T.transpose * Q'.map ι = -(Q'.map ι * T)) :
      (c • T).transpose * Q'.map ι = -(Q'.map ι * (c • T)) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h, smul_neg]
  have ht : (X * X).trace = 8 := by
    unfold X RationalChange.act
    rw [mul_assoc, ← mul_assoc R.v, ← mul_assoc R.v, R.vl, one_mul, ← mul_assoc,
      trace_mul_comm, ← mul_assoc, ← mul_assoc, R.vl, one_mul, TernaryComparison.ternary_grade_trace hB hs]
  have hu (T : Mat 3) (h : (T * T).trace = 8) : ((c • T) * (c • T)).trace = c * c * 8 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, h, smul_eq_mul]
  obtain ⟨S, hS, he⟩ := rat_conj hC hi' hj (hk X (skew_act hB hR)) (hk Y (Rotation.grade_skew hC))
    ((hu X ht).trans (hu Y (TernaryComparison.ternary_grade_trace hC hs')).symm)
    (by rw [hu X ht]; exact mul_ne_zero (mul_ne_zero hc hc) (by norm_num))
  refine ⟨S * R, ?_, weight_of_grade hB.basis hC.basis ?_⟩
  · obtain ⟨d, hd, h⟩ := hR
    exact ⟨d, hd, fun u v => by rw [RationalChange.mul_l, ← mulVec_mulVec, ← mulVec_mulVec, hS, h]⟩
  rw [Matrix.mul_smul, Matrix.smul_mul] at he
  have hv := congrArg (· * R.l) (smul_right_injective _ hc he)
  simpa only [X, RationalChange.act, mul_assoc, R.vl, mul_one, RationalChange.mul_l] using hv

end
end ZilberPink.Fuchsian.SpinSquare.Cross
