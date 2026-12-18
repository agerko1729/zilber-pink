import ZilberPink.DetectorPairing
import ZilberPink.OrbitRank

/-!
# Similitudes of the polarization

Proportionality to a rational form is detected by pairs of matrix
entries. The resulting rational equations on the general linear group
contain the Hodge torus, by orthogonality of the Hodge summands.
Differentiating the same equations along an arc at the identity gives
the infinitesimal constraint without choosing a varying multiplier.
-/

namespace ZilberPink.Coordinates

open scoped Topology
open Filter

variable {r : ℕ}

/-- Invertible matrices preserving the rational pairing up to a nonzero scalar. -/
def similitudeGroup (Q : Matrix (Fin r) (Fin r) ℚ) : Set (Mat r) :=
  {g | g.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧
    g.transpose * Q.map (algebraMap ℚ ℂ) * g = c • Q.map (algebraMap ℚ ℂ)}

private noncomputable def pull (g M : Mat r) : Mat r := g.transpose * M * g

private theorem pull_mul (g h M : Mat r) : pull (g * h) M = pull h (pull g M) := by
  simp only [pull, Matrix.transpose_mul, mul_assoc]

private theorem pull_smul (g M : Mat r) (c : ℂ) : pull g (c • M) = c • pull g M := by
  simp only [pull, mul_smul_comm, smul_mul_assoc]

private theorem pull_injective {g : Mat r} (hg : g.det ≠ 0) : Function.Injective (pull g) := by
  intro M N h
  have he := congrArg (pull g⁻¹) h
  rw [← pull_mul, ← pull_mul, g.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hg)] at he
  simpa [pull] using he

private theorem proportional {M N : Mat r} (hN : N ≠ 0)
    (h : ∀ i j k l, M i j * N k l = M k l * N i j) : ∃ c : ℂ, M = c • N := by
  obtain ⟨k, l, hkl⟩ : ∃ k l, N k l ≠ 0 := by
    by_contra! he
    exact hN (Matrix.ext he)
  refine ⟨M k l / N k l, ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hkl]
  exact h i j k l

private theorem mem_iff_cross (Q : Matrix (Fin r) (Fin r) ℚ) (g : Mat r) :
    g ∈ similitudeGroup Q ↔ g.det ≠ 0 ∧ ∀ i j k l,
      pull g (Q.map (algebraMap ℚ ℂ)) i j * (Q k l : ℂ) =
        pull g (Q.map (algebraMap ℚ ℂ)) k l * (Q i j : ℂ) := by
  let N := Q.map (algebraMap ℚ ℂ)
  change (g.det ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ pull g N = c • N) ↔
    g.det ≠ 0 ∧ ∀ i j k l, pull g N i j * N k l = pull g N k l * N i j
  constructor
  · rintro ⟨hg, c, _, hc⟩
    refine ⟨hg, fun i j k l => ?_⟩
    rw [hc]
    exact mul_right_comm c _ _
  · rintro ⟨hg, he⟩
    by_cases hN : N = 0
    · exact ⟨hg, 1, one_ne_zero, by simp [hN, pull]⟩
    obtain ⟨c, hc⟩ := proportional hN he
    refine ⟨hg, c, ?_, hc⟩
    rintro rfl
    exact hN (pull_injective hg (by simpa [pull] using hc))

/-- The similitude condition is rational even when the multiplier is complex. -/
theorem rational_similitudeGroup (Q : Matrix (Fin r) (Fin r) ℚ) :
    RationalGroup (similitudeGroup Q) := by
  let N := Q.map (algebraMap ℚ ℂ)
  constructor
  · let P (i j : Fin r) : MvPolynomial (Fin r × Fin r) ℚ :=
      ∑ b, (∑ a, MvPolynomial.X (a, i) * MvPolynomial.C (Q a b)) * MvPolynomial.X (b, j)
    let H (i j k l : Fin r) := P i j * MvPolynomial.C (Q k l) - P k l * MvPolynomial.C (Q i j)
    refine ⟨{f | ∃ i j k l, f = H i j k l}, ?_⟩
    ext g
    let e := MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij : Fin r × Fin r => g ij.1 ij.2)
    have hp (i j) : e (P i j) = pull g N i j := by
      simp [e, P, pull, N, Matrix.mul_apply]
    have hh (i j k l) : e (H i j k l) = 0 ↔
        pull g N i j * (Q k l : ℂ) = pull g N k l * (Q i j : ℂ) := by
      simp only [H, map_sub, sub_eq_zero, map_mul, hp]
      simp [e]
    rw [mem_iff_cross]
    constructor
    · rintro ⟨hg, h⟩
      refine ⟨hg, ?_⟩
      rintro _ ⟨i, j, k, l, rfl⟩
      exact (hh i j k l).mpr (h i j k l)
    · rintro ⟨hg, h⟩
      exact ⟨hg, fun i j k l => (hh i j k l).mp (h _ ⟨i, j, k, l, rfl⟩)⟩
  · exact ⟨by simp, 1, one_ne_zero, by simp⟩
  · rintro g ⟨hg, c, hc, he⟩ h ⟨hh, d, hd, hf⟩
    refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hg hh, c * d, mul_ne_zero hc hd, ?_⟩
    change pull (g * h) N = (c * d) • N
    change pull g N = c • N at he
    change pull h N = d • N at hf
    rw [pull_mul, he, pull_smul, hf, smul_smul]
  · rintro g ⟨hg, c, hc, he⟩
    obtain ⟨h, hh, hgh, hhg⟩ := rational_GL.inverse_mem g hg
    refine ⟨h, ⟨hh, c⁻¹, inv_ne_zero hc, ?_⟩, hgh, hhg⟩
    change pull h N = c⁻¹ • N
    change pull g N = c • N at he
    apply pull_injective hg
    rw [← pull_mul, hhg, pull_smul, he, smul_smul, inv_mul_cancel₀ hc, one_smul]
    simp [pull]

variable {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem torus_le_similitudeGroup (hB : Polarized w a Q B) :
    hodgeTorus w a B ⊆ similitudeGroup Q := by
  intro g hg
  refine ⟨torus_invertible w a B hB.basis hg, ?_⟩
  obtain ⟨z, hz, h⟩ := hg
  let N := Q.map (algebraMap ℚ ℂ)
  let d := fun i => z ^ a i * (star z) ^ (w - a i)
  have he : g * B = B * Matrix.diagonal d := by
    ext i j
    rw [h, Matrix.mul_diagonal, mul_assoc]
  have hc (i j : Fin r) : pull B N i j = pairing Q (B.col i) (B.col j) := by
    rw [pairing_eq_dotProduct, pull, mul_assoc]
    rfl
  have hz' : star z ≠ 0 := star_ne_zero.mpr hz
  refine ⟨z ^ w * (star z) ^ w, mul_ne_zero (zpow_ne_zero _ hz) (zpow_ne_zero _ hz'), ?_⟩
  change pull g N = _ • N
  apply pull_injective hB.basis
  rw [← pull_mul, he, pull_mul, pull_smul]
  ext i j
  rw [pull, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply, smul_eq_mul, mul_right_comm (d i)]
  by_cases hij : a i + a j = w
  · have hd : d i * d j = z ^ w * (star z) ^ w := by
      unfold d
      rw [mul_mul_mul_comm, ← zpow_add₀ hz, ← zpow_add₀ hz', hij,
        show w - a i + (w - a j) = w by omega]
    rw [hd]
  · have hv : pull B N i j = 0 :=
      (hc i j).trans (hB.orthogonal _ _ _ _ (column_in_piece a B i) (column_in_piece a B j) hij)
    rw [hv, mul_zero, mul_zero]

theorem pointGroup_le_similitudeGroup (hB : Polarized w a Q B) :
    pointGroup w a B ⊆ similitudeGroup Q :=
  pointGroup_le w a B (rational_similitudeGroup Q) (torus_le_similitudeGroup hB)

theorem pointGroup_pairing (hB : Polarized w a Q B) {g : Mat r} (hg : g ∈ pointGroup w a B) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v u, pairing Q (g.mulVec v) (g.mulVec u) = c * pairing Q v u := by
  obtain ⟨_, c, hc, he⟩ := pointGroup_le_similitudeGroup hB hg
  refine ⟨c, hc, fun v u => ?_⟩
  rw [pairing_eq_dotProduct, pairing_eq_dotProduct, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, he, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]

private theorem pull_deriv {f : ℂ → Mat r} {T : Mat r} (M : Mat r) (h₀ : f 0 = 1)
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (T i j) 0) (i j : Fin r) :
    HasDerivAt (fun t => pull (f t) M i j) ((T.transpose * M + M * T) i j) 0 := by
  have hu (i j : Fin r) : HasDerivAt (fun t => ((f t).transpose * M) i j) ((T.transpose * M) i j) 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact HasDerivAt.fun_sum fun l _ => (hf l i).mul_const (M l j)
  have hd : HasDerivAt (fun t => pull (f t) M i j)
      (((T.transpose * M) * f 0 + ((f 0).transpose * M) * T) i j) 0 := by
    unfold pull
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    change HasDerivAt (fun t => ∑ l, ((f t).transpose * M) i l * f t l j) _ 0
    exact HasDerivAt.fun_sum fun l _ => (hu i l).fun_mul (hf l j)
  simpa only [h₀, Matrix.transpose_one, mul_one, one_mul] using hd

/-- Differentiating the defining equations at the identity. -/
theorem lie_similitudeGroup {T : Mat r} (hT : T ∈ lie (similitudeGroup Q)) :
    ∃ c : ℂ, T.transpose * Q.map (algebraMap ℚ ℂ) + Q.map (algebraMap ℚ ℂ) * T =
      c • Q.map (algebraMap ℚ ℂ) := by
  let N := Q.map (algebraMap ℚ ℂ)
  change ∃ c : ℂ, T.transpose * N + N * T = c • N
  by_cases hn : N = 0
  · exact ⟨0, by simp [hn]⟩
  obtain ⟨f, h₀, he, hf⟩ := hT
  have hd (i j) : HasDerivAt (fun t => f t i j) (T i j) 0 := by
    rw [← (hf i j).2]
    exact (hf i j).1.differentiableAt.hasDerivAt
  apply proportional hn
  intro i j k l
  have hh : (fun t => pull (f t) N i j * N k l) =ᶠ[𝓝 0] (fun t => pull (f t) N k l * N i j) :=
    he.mono fun t ht => ((mem_iff_cross Q (f t)).mp ht).2 i j k l
  have h := hh.deriv_eq
  rwa [((pull_deriv N h₀ hd i j).mul_const _).deriv,
    ((pull_deriv N h₀ hd k l).mul_const _).deriv] at h

theorem lie_pointGroup_similitude (hB : Polarized w a Q B) {T : Mat r}
    (hT : T ∈ lie (pointGroup w a B)) :
    ∃ c : ℂ, T.transpose * Q.map (algebraMap ℚ ℂ) + Q.map (algebraMap ℚ ℂ) * T =
      c • Q.map (algebraMap ℚ ℂ) := by
  obtain ⟨f, h₀, he, hf⟩ := hT
  exact lie_similitudeGroup ⟨f, h₀, he.mono (fun _ ht => pointGroup_le_similitudeGroup hB ht), hf⟩

theorem lie_pointGroup_pairing (hB : Polarized w a Q B) {T : Mat r}
    (hT : T ∈ lie (pointGroup w a B)) :
    ∃ c : ℂ, ∀ v u, pairing Q (T.mulVec v) u + pairing Q v (T.mulVec u) = c * pairing Q v u := by
  obtain ⟨c, hc⟩ := lie_pointGroup_similitude hB hT
  refine ⟨c, fun v u => ?_⟩
  simp only [pairing_eq_dotProduct]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← dotProduct_add, ← Matrix.add_mulVec, hc, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

end ZilberPink.Coordinates
