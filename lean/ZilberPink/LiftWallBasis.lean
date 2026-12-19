import ZilberPink.ACBConjugator

/-!
# An equivariant basis of a limiting Hodge splitting

Choose a positive height using only the set of heights where
alignment is invertible. This set is preserved by changes of
marking, so the same choice works after any such change.
-/

namespace ZilberPink.Coordinates.JointCusp.Wall

open Set Function Filter PuncturedLine Matrix
open scoped Matrix.Norms.Elementwise Topology
noncomputable section

variable {r : ℕ} {w : ℤ} (a : Fin r → ℤ) {Q : Matrix (Fin r) (Fin r) ℚ}

def adapted (B C : Mat r) := align a (parts a B) (parts a C) * C

def height (B : Mat r) (F : ℝ → Mat r) :=
  Classical.epsilon (fun y => 0 < y ∧ (adapted a B (F y)).det ≠ 0)

def basis (B : Mat r) (F : ℝ → Mat r) := adapted a B (F (height a B F))

variable {a} {B C A : Mat r} {F G : ℝ → Mat r}

theorem height_good (hB : Polarized w a Q B) (hf : ∀ y, 0 < y → Polarized w a Q (F y))
    (ht : Tendsto (fun y => parts a (F y)) atTop (𝓝 (parts a B))) :
    0 < height a B F ∧ (basis a B F).det ≠ 0 := by
  have hc : Continuous (fun t => (align a (parts a B) t).det) :=
    ((continuous_align a).comp (continuous_const.prodMk continuous_id)).matrix_det
  have hn : (align a (parts a B) (parts a B)).det ≠ 0 := by rw [(splits_parts hB).align_self,det_one]; exact one_ne_zero
  have he : ∀ᶠ y in (atTop : Filter ℝ), 0 < y ∧ (adapted a B (F y)).det ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (hc.continuousAt.eventually_ne hn)] with y hy he
    exact ⟨hy,by rw [adapted,det_mul]; exact mul_ne_zero he (hf y hy).basis⟩
  exact Classical.epsilon_spec he.exists

theorem basis_spec (hB : Polarized w a Q B) (hf : ∀ y, 0 < y → Polarized w a Q (F y))
    (ht : Tendsto (fun y => parts a (F y)) atTop (𝓝 (parts a B))) :
    Polarized w a Q (basis a B F) ∧ parts a (basis a B F) = parts a B := by
  obtain ⟨hy,hd⟩ := height_good hB hf ht
  have h : (align a (parts a B) (parts a (F (height a B F)))).det ≠ 0 := by
    rw [basis,adapted,det_mul] at hd
    exact left_ne_zero_of_mul hd
  have he : parts a (basis a B F) = parts a B := (splits_parts hB).parts_align (hf _ hy) h
  exact ⟨(he.symm ▸ splits_parts hB).polarized hd hB,he⟩

theorem adapted_mul (hA : A.det ≠ 0) (h : parts a C = parts a (A*B)) (D : Mat r) :
    adapted a C (A*D) = A * adapted a B D := by
  have hc : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)
  have hh (E : Mat r) : A⁻¹ * (A * E) = E := by rw [← mul_assoc,hc,one_mul]
  unfold adapted
  rw [h]
  unfold align
  simp only [parts_conjugate,Finset.sum_mul,Finset.mul_sum,mul_assoc,hh]

theorem basis_mul (hA : A.det ≠ 0) (hf : ∀ y, 0 < y → G y = A * F y)
    (ht : Tendsto (fun y => parts a (F y)) atTop (𝓝 (parts a B)))
    (ht' : Tendsto (fun y => parts a (G y)) atTop (𝓝 (parts a C)))
    (hy : 0 < height a B F) : basis a C G = A * basis a B F := by
  let q := fun (t : ℤ → Mat r) (p : ℤ) => A * t p * A⁻¹
  have hq : Continuous q := continuous_pi fun i => (continuous_const.mul (continuous_apply i)).mul continuous_const
  have h : parts a C = parts a (A*B) := by
    have he : ∀ᶠ y in (atTop : Filter ℝ), q (parts a (F y)) = parts a (G y) :=
      (eventually_gt_atTop (0:ℝ)).mono fun y hy => by rw [hf y hy];exact (funext (parts_conjugate a A (F y))).symm
    exact (tendsto_nhds_unique ht' (((hq.tendsto _).comp ht).congr' he)).trans (funext (parts_conjugate a A B)).symm
  have he : height a C G = height a B F := by
    unfold height
    apply congrArg Classical.epsilon
    funext y
    by_cases hy : 0 < y
    · rw [hf y hy,adapted_mul hA h,det_mul,mul_ne_zero_iff,and_iff_right hA]
    simp [hy]
  rw [basis,basis,he,hf _ hy,adapted_mul hA h]

end
end ZilberPink.Coordinates.JointCusp.Wall
