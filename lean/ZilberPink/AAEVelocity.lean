import ZilberPink.Plucker
import ZilberPink.ResidueMatrix

/-!
# Choosing graph velocities by a maximal projected minor

No bound is required for the input velocities or the change of
basis. A moderate graph differential suffices to bound the resulting
velocities. A single coordinate projection is a left inverse of the
projected velocities along the ultrafilter.
-/

namespace ZilberPink.Precision

open Filter
noncomputable section

variable {n m k : ℕ}

theorem exists_bounded_columns (A : Matrix (Fin n) (Fin k) ℂ) (hA : LinearIndependent ℂ A.col) :
    ∃ s : Fin k → Fin n, (A.submatrix s id).det ≠ 0 ∧
      ∀ i j, ‖(A * (A.submatrix s id)⁻¹) i j‖ ≤ 1 := by
  classical
  obtain ⟨t,ht⟩ : ∃ t, Plucker.minors A t ≠ 0 := by
    by_contra! hz
    exact Plucker.minors_ne_zero hA (funext hz)
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ (fun t => ‖Plucker.minors A t‖)
    ⟨t,Finset.mem_univ t⟩
  have hp := (norm_pos_iff.mpr ht).trans_le (hs t (Finset.mem_univ t))
  refine ⟨s,norm_pos_iff.mp hp,fun i j => ?_⟩
  rw [Plucker.normalized_entry,norm_div,div_le_one hp]
  exact hs _ (Finset.mem_univ _)

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {P : ℕ → Matrix (Fin n) (Fin m) ℂ} {H : ℕ → Matrix (Fin m) (Fin n) ℂ}
    {v : ℕ → Matrix (Fin m) (Fin k) ℂ}

/-- The change of basis is invertible eventually. -/
theorem exists_bounded_velocities (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hi : ∀ᶠ a in (L : Filter ℕ), LinearIndependent ℂ (P a * v a).col)
    (hm : ∀ i j, Moderate L u g (fun a => H a i j))
    (he : ∀ᶠ a in (L : Filter ℕ), v a = H a * (P a * v a)) :
    ∃ (s : Fin k → Fin n) (R : ℕ → Matrix (Fin k) (Fin k) ℂ),
      (∀ i j, Moderate L u g (fun a => (v a * R a) i j)) ∧
      ∀ᶠ a in (L : Filter ℕ), (R a).det ≠ 0 ∧ (P a * (v a * R a)).submatrix s id = 1 ∧
        ∀ i j, ‖(P a * (v a * R a)) i j‖ ≤ 1 := by
  let A := fun a => P a * v a
  obtain ⟨s,hs⟩ := Ultrafilter.eventually_exists_iff.mp (hi.mono fun a h => exists_bounded_columns (A a) h)
  let R := fun a => ((A a).submatrix s id)⁻¹
  have hb (i j) : Moderate L u g (fun a => (A a * R a) i j) := by
    apply (moderate_one L u g).of_norm_le
    exact hs.mono fun _ h => le_trans (h.2 i j) norm_one.ge
  refine ⟨s,R,?_,?_⟩
  · intro i j
    apply (moderate_matMul hu hm hb i j).congr
    filter_upwards [he] with a h
    rw [← Matrix.mul_assoc,← h]
  filter_upwards [hs] with a h
  rw [← Matrix.mul_assoc]
  have he : (A a).submatrix s id * R a = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.1)
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_one] at hd
  exact ⟨right_ne_zero_of_mul_eq_one hd,he,h.2⟩

end
end ZilberPink.Precision
