import Mathlib.LinearAlgebra.Matrix.Integer
import ZilberPink.GlobalCounts.TensorCount
import ZilberPink.HodgeHeight.Grading

/-!
# Simultaneous tests with the integral polarization

## Clearing the polarization

Scaling the polarization leaves the form on endomorphisms unchanged.
In the padded tensor representation each word contributes a power of
the scale equal to the number of unpadded row letters.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix Tensor EndHodge PointSeparator
open private EndHodge.pair_inv_smul from ZilberPink.ENPolarization
noncomputable section

variable {r m k b : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {F : Mat r} {d : ℚ}

theorem integral_den (Q : Matrix (Fin r) (Fin r) ℚ) :
    FixedSpan.Integral (((Q.den : ℚ) • Q).map (algebraMap ℚ ℂ)) := by
  intro i j
  have h := (div_eq_iff (Nat.cast_ne_zero.mpr Q.den_ne_zero)).mp (Q.num_div_den i j)
  refine ⟨Q.num i j, ?_⟩
  change (Q.num i j : ℂ) = ((Q.den * Q i j : ℚ) : ℂ)
  rw [mul_comm, ← h, Rat.cast_intCast]

private theorem pairing_smul (v u : Vec r) :
    pairing (d • Q) v u = (d : ℂ) * pairing Q v u := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Finset.mul_sum, mul_assoc]

theorem polarized_smul (hF : Polarized w a Q F) (hd : 0 < d) : Polarized w a (d • Q) F := by
  refine ⟨hF.basis, ?_, ?_, hF.realForm, ?_, ?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hd.ne') hF.nondegenerate
  · intro i j
    simp only [Matrix.smul_apply, smul_eq_mul, hF.parity i j, mul_left_comm]
  · intro i j v u hv hu h
    rw [pairing_smul, hF.orthogonal i j v u hv hu h, mul_zero]
  · intro i v hv hn
    rw [pairing_smul, mul_left_comm, Complex.mul_re, Complex.ratCast_re,
      Complex.ratCast_im, zero_mul, sub_zero]
    exact mul_pos (Rat.cast_pos.mpr hd) (hF.positive i v hv hn)

theorem form_smul (hQ : Q.det ≠ 0) (hd : d ≠ 0) : form (d • Q) = form Q :=
  EndHodge.pair_inv_smul hQ hd

private theorem degree_le (i : Word r m k) : Tensor.degree i ≤ k * m := by
  calc
    _ ≤ ∑ _ : Fin k, ∑ _ : Fin m, 1 := Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun l _ => by cases (i j).1 l <;> simp
    _ = k * m := by simp

variable {v : Word r m k → ℂ}

/-- Exact scaling rule, including words with different amounts of padding. -/
theorem pair_smul_eq (hF : Polarized w a Q F) (hv : v ∈ hodgeVectors w a F m k p)
    {T : Mat r} (hT : Tᴴ * T = (Q.map (algebraMap ℚ ℂ)).transpose * torusOperator w a F Complex.I)
    (d : ℚ) :
    (Tensor.pair m k (d • Q) v v).re =
      ∑ i, (d : ℝ)^Tensor.degree i * ‖(rho m k T).mulVec v i‖^2 := by
  let C := (d : ℂ) • (1 : Mat r)
  have he : (d • Q).map (algebraMap ℚ ℂ) = Q.map (algebraMap ℚ ℂ) * C := by
    rw [show C = (d : ℂ) • (1 : Mat r) from rfl, mul_smul_comm, mul_one]
    ext i j
    exact Rat.cast_mul ..
  have hc : T * C = C * T := by simp [C]
  have ht := (Intrinsic.tensor_frame hF hv hT).1
  rw [Tensor.pair, he, rho_mul, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← ht,
    mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← rho_mul, hc, rho_mul,
    ← mulVec_mulVec, show C = (d : ℂ) • (1 : Mat r) from rfl, rho_scalar]
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, mul_left_comm, ← Rat.cast_pow,
    Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero, Rat.cast_pow]
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]

theorem pair_smul_le (hF : Polarized w a Q F) (hv : v ∈ hodgeVectors w a F m k p)
    (hd : 1 ≤ d) (hm : m ≤ b) (hk : k ≤ b) :
    (Tensor.pair m k (d • Q) v v).re ≤ (d : ℝ)^(b * b) * (Tensor.pair m k Q v v).re := by
  obtain ⟨T, _, hT, _⟩ := Intrinsic.frame hF
  rw [pair_smul_eq hF hv hT, (Intrinsic.tensor_frame hF hv hT).2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact pow_le_pow_right₀ (by exact_mod_cast hd) ((degree_le i).trans (Nat.mul_le_mul hk hm))

/-- A fixed format bound permits clearing the polarization at the
expense of a fixed multiplicative constant in the length. -/
theorem shortLine_smul {L : Submodule ℂ (Mat r)} {s : ℤ} {H d : ℕ}
    (hF : Polarized w a Q F) (h : ShortLine w a Q F L b H s) (hd : 1 ≤ d) :
    ShortLine w a ((d : ℚ) • Q) F L b (d^(b * b) * H) s := by
  obtain ⟨hg, m, hm, k, hk, v, hi, hn, ht, hh, hs⟩ := h
  refine ⟨hg, m, hm, k, hk, v, hi, hn, ht, ?_, hs⟩
  let D := detector hi hn
  obtain ⟨p, hp⟩ := D.exists_homogeneousWeight hF.basis ht
  have hv : v ∈ hodgeVectors w a F m k p := ⟨hi, D.balanced_of_torus hF ht, hp⟩
  refine (pair_smul_le hF hv (Nat.one_le_cast.mpr hd) hm hk).trans ?_
  rw [Rat.cast_natCast, Nat.cast_mul, Nat.cast_pow, mul_pow]
  let c := (d : ℝ)^(b * b)
  have hc : 1 ≤ c := one_le_pow₀ (Nat.one_le_cast.mpr hd)
  have hcc : c ≤ c^2 := by rw [pow_two]; exact le_mul_of_one_le_right (zero_le_one.trans hc) hc
  exact (mul_le_mul_of_nonneg_left hh (zero_le_one.trans hc)).trans
    (mul_le_mul_of_nonneg_right hcc (sq_nonneg _))

end
end ZilberPink.Coordinates.HodgeTensors

/-!
## Joint annihilators of short balanced tensors

The cutoff uses the integral polarization in a fixed marking.
Both tensor format indices range over all natural numbers.
The joint kernel lies in the Lie algebra of the stabilizer of
every nonzero line tested by the cutoff.
-/

namespace ZilberPink.Coordinates.HodgeTensors
open Matrix Tensor
open PointSeparator (detector rational_stabilizer)
noncomputable section

variable {r : ℕ} {w s t : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {F : Mat r} {L : Submodule ℂ (Mat r)} {H K b : ℕ}

def integralForm (Q : Matrix (Fin r) (Fin r) ℚ) := (Q.den : ℚ) • Q

def kernel (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (F : Mat r) (H : ℕ) :
    Submodule ℂ (Mat r) where
  carrier := {X | ∀ (m k : ℕ) (v : Word r m k → ℂ), IntegralVec v → Balanced w a F v →
    (Tensor.pair m k Q v v).re ≤ (H : ℝ)^2 → (QuadraticLie.diff m k X).mulVec v = 0}
  zero_mem' _ _ _ _ _ _ := by rw [map_zero, zero_mulVec]
  add_mem' hx hy m k v hi hb hh := by
    rw [map_add, add_mulVec, hx m k v hi hb hh, hy m k v hi hb hh, add_zero]
  smul_mem' c _ hx m k v hi hb hh := by rw [map_smul, smul_mulVec, hx m k v hi hb hh, smul_zero]

theorem grade_mem_kernel (hF : F.det ≠ 0) : grade w a F ∈ kernel w a Q F H :=
  fun _ _ _ _ hb _ => QuadraticLie.diff_grade_zero hF hb

theorem kernel_anti (h : H ≤ K) : kernel w a Q F K ≤ kernel w a Q F H :=
  fun _ hx m k v hi hb hh => hx m k v hi hb
    (hh.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) _))

theorem kernel_le_stabilizer {m k : ℕ} {v : Word r m k → ℂ} (hi : IntegralVec v) (hn : v ≠ 0)
    (hb : Balanced w a F v) (hh : (Tensor.pair m k Q v v).re ≤ (H : ℝ)^2) :
    kernel w a Q F H ≤ lieSpace (rational_stabilizer hi hn) := by
  intro X hx
  refine ((detector hi hn).mem_lieSpace_iff _ X).mpr ⟨0, fun i => ?_⟩
  have ht := QuadraticLie.diff_flow X v i
  rw [hx m k v hi hb hh] at ht
  rw [zero_mul]
  exact ht

/-- Test the filtered rank of the joint kernel within the ambient Lie space. -/
def ShortFamily (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (F : Mat r)
    (L : Submodule ℂ (Mat r)) (H : ℕ) (s : ℤ) : Prop :=
  grade w a F ∈ L ∧ Filtered.rank (parabolicSpace a F) (L ⊓ kernel w a (integralForm Q) F H) ≤ s

theorem ShortFamily.mono (h : ShortFamily w a Q F L H s) (hH : H ≤ K) (hs : s ≤ t) :
    ShortFamily w a Q F L K t :=
  ⟨h.1, (Filtered.rank_mono _ (inf_le_inf_left L (kernel_anti hH))).trans (h.2.trans hs)⟩

theorem shortFamily_of_line (hF : Polarized w a Q F) (h : PointSeparator.ShortLine w a Q F L b H s) :
    ShortFamily w a Q F L (Q.den^(b * b) * H) s := by
  obtain ⟨hg, m, _, k, _, v, hi, hn, ht, hh, hs⟩ := shortLine_smul hF h (Nat.pos_of_ne_zero Q.den_ne_zero)
  have he := kernel_le_stabilizer hi hn ((detector hi hn).balanced_of_torus hF ht) hh
  exact ⟨hg, (Filtered.rank_mono _ (inf_le_inf_left L he)).trans hs⟩

variable {B : ModelObj} {V : Variation B.M r} {z : B.X} {Z : Subvariety B.X}

def ShortMember (V : Variation B.M r) (z : B.X) (L : Submodule ℂ (Mat r))
    (H : ℕ) (Z : Subvariety B.X) (s : ℤ) : Prop :=
  ∃ x ∈ (Z : Set B.X), V.dimPointLie x = V.data.g Z ∧ ∃ γ : Path (B.M.point x) (B.M.point z),
    ShortFamily V.weight V.label (V.Q z) (V.transportedFrame γ).val L H s

theorem ShortMember.mono (h : ShortMember V z L H Z s) (hH : H ≤ K) (hs : s ≤ t) :
    ShortMember V z L K Z t := by
  obtain ⟨x, hx, hg, γ, h⟩ := h
  exact ⟨x, hx, hg, γ, h.mono hH hs⟩

theorem shortMember_of_line (h : PointSeparator.ShortMember V z L b H Z s) :
    ShortMember V z L ((V.Q z).den^(b * b) * H) Z s := by
  obtain ⟨x, hx, hg, γ, h⟩ := h
  exact ⟨x, hx, hg, γ, shortFamily_of_line (V.polarized_transportedFrame γ) h⟩

end
end ZilberPink.Coordinates.HodgeTensors
