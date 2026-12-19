import ZilberPink.PointMotionTrace
import ZilberPink.PointMotionAlign
import ZilberPink.AAVNorm
import ZilberPink.ResidueMatrix

/-!
# Alignment at finite logarithmic precision
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix Filter Set Energy.Dirichlet PuncturedLine Precision
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {B : Mat r} {z : ℂ}

variable {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ} (hu : 0 ≤ g ∧ Tendsto u l atTop)
    {U : ℕ → ℝ} {F G : ℕ → Mat r}

private theorem entry_le (T : Mat r) (i j : Fin r) : ‖T i j‖ ≤ ‖T‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [TraceDistance.norm_sq,← Energy.Hermitian.frobeniusSq_trace]
  exact Finset.single_le_sum (f := fun p : Fin r × Fin r => ‖T p.1 p.2‖^2) (fun _ _ => _root_.sq_nonneg _)
    (Finset.mem_univ (i,j))

include hu in
private theorem moderate_parts (hU : Moderate l u g (fun b => (U b:ℂ)))
    (h : ∀ᶠ b in l, Polarized w a Q (F b) ∧ ∀ i, (weilForm w a Q (F b) i i).re ≤ U b)
    (p : ℤ) (i j : Fin r) : Moderate l u g (fun b => parts a (F b) p i j) := by
  obtain ⟨C,hC,hp⟩ := exists_parts_bound Q i j
  apply ((moderate_const hu (↑(C*r):ℂ)).mul hu hU).of_norm_le
  filter_upwards [h] with b h
  rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact ((hp _ _ _ _ h.1).trans (mul_le_mul_of_nonneg_left (trace_of_diagonal h.2) hC)).trans (le_abs_self _)

include hu in
theorem negligible_align (hU : Moderate l u g (fun b => (U b:ℂ)))
    (hF : ∀ᶠ b in l, Polarized w a Q (F b) ∧ ∀ i, (weilForm w a Q (F b) i i).re ≤ U b)
    (hG : ∀ᶠ b in l, Polarized w a Q (G b) ∧ ∀ i, (weilForm w a Q (G b) i i).re ≤ U b)
    (hd : NegligibleNorm l u g (fun b => grade w a (G b) - grade w a (F b))) (i j : Fin r) :
    Negligible l u g (fun b => (1 - align a (parts a (G b)) (parts a (F b))) i j) := by
  let A := fun b => grade w a (G b) - grade w a (F b)
  have ha (i j) : Negligible l u g (fun b => A b i j) := by
    apply Negligible.of_norm_le hd
    exact .of_forall fun b => by simpa using entry_le (A b) i j
  have ht (p q : ℤ) (hpq : p ≠ q) : Negligible l u g (fun b => (parts a (G b) p * parts a (F b) q) i j) := by
    let P := fun b => parts a (G b) p
    let T := fun b => parts a (F b) q
    have hv := negligible_matMul_left hu (A := fun b => P b * A b) (B := T)
      (negligible_matMul_right hu (A := P) (B := A) (moderate_parts hu hU hG p) ha)
      (moderate_parts hu hU hF q) i j
    apply ((moderate_const hu ((2*(p-q):ℤ):ℂ)⁻¹).mul_negligible hu hv).congr
    filter_upwards [hF,hG] with b hF hG
    exact (congrFun (congrFun (parts_cross_grade hF.1 hG.1 hpq) i) j).symm
  let S := Finset.univ.image a
  apply (Negligible.sum hu S (fun p _ => Negligible.sum hu (S.erase p)
    (fun q hq => ht p q (Finset.ne_of_mem_erase hq).symm))).congr
  filter_upwards [hF,hG] with b hF hG
  rw [align_defect hF.1 hG.1]
  simp only [Matrix.sum_apply,S]

end
end ZilberPink.Coordinates.DiskMetric
