import ZilberPink.PointMotionClose

/-!
# Matching the filtration of a nearby splitting

Only the coefficients of the given filtration frame have
to be moderate. Its inverse is never estimated.
-/

namespace ZilberPink.Coordinates.DiskMetric

open Matrix Filter Set Energy.Dirichlet PuncturedLine Precision
open scoped Topology Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {B : Mat r} {z : ℂ}

variable {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ} (hu : 0 ≤ g ∧ Tendsto u l atTop)
    {U : ℕ → ℝ} {F G A : ℕ → Mat r}

include hu in
theorem exists_close_frame (hU : Moderate l u g (fun b => (U b:ℂ)))
    (hF : ∀ᶠ b in l, Polarized w a Q (F b) ∧ ∀ i, (weilForm w a Q (F b) i i).re ≤ U b)
    (hG : ∀ᶠ b in l, Polarized w a Q (G b) ∧ ∀ i, (weilForm w a Q (G b) i i).re ≤ U b)
    (hd : NegligibleNorm l u g (fun b => grade w a (G b) - grade w a (F b)))
    (ha : ∀ i j, Moderate l u g (fun b => A b i j))
    (hA : ∀ᶠ b in l, (A b).det ≠ 0 ∧ ∀ p, step a (A b) p = step a (F b) p) :
    ∃ B : ℕ → Mat r, (∀ i j, Negligible l u g (fun b => A b i j - B b i j)) ∧
      ∀ᶠ b in l, (B b).det ≠ 0 ∧ ∀ p, step a (B b) p = step a (G b) p := by
  let T := fun b => align a (parts a (G b)) (parts a (F b))
  have ht (i j) : Negligible l u g (fun b => (1 - T b) i j) :=
    negligible_align hu hU hF hG hd i j
  have hlim : Tendsto T l (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (tendsto_const_nhds (x := (1:Mat r) i j)).sub ((ht i j).tendsto_zero hu)
    simpa only [Matrix.sub_apply,sub_sub_cancel,sub_zero] using h
  have hT : ∀ᶠ b in l, (T b).det ≠ 0 :=
    hlim.eventually (continuous_id.matrix_det.continuousAt.eventually_ne (by simp))
  refine ⟨fun b => T b * A b,fun i j => ?_,?_⟩
  · simpa only [sub_mul,one_mul,Matrix.sub_apply] using
      negligible_matMul_left hu (A := fun b => 1 - T b) (B := A) ht ha i j
  filter_upwards [hF,hG,hT,hA] with b hF hG hT hA
  have hn (B : Mat r) (hB : B.det ≠ 0) : (T b * B).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hT hB
  refine ⟨hn _ hA.1,fun p => ?_⟩
  have hh := (splits_parts hG.1).parts_align hF.1 hT
  calc
    step a (T b * A b) p = (T b).mulVec '' step a (A b) p := columnSpace_mul ..
    _ = (T b).mulVec '' step a (F b) p := by rw [hA.2]
    _ = step a (T b * F b) p := (columnSpace_mul ..).symm
    _ = _ := steps_eq_of_parts (hn _ hF.1.basis) hG.1.basis hh p

end
end ZilberPink.Coordinates.DiskMetric
