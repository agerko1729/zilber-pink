import ZilberPink.ABLLocus
import ZilberPink.ACGEmbedding

/-!
# Integral points of a rational matrix group at a prime

The subgroup is defined by rational equations in the local field.
An abstract field embedding justifies the group operations. The
inclusion of integral units contains a neighborhood of the identity.
-/

namespace ZilberPink.Coordinates.PadicLie

open Filter Set DyadicOrbit.MatrixRows
open scoped Topology
noncomputable section

abbrev IntegralUnit (r p : ℕ) [Fact p.Prime] := (Matrix (Fin r) (Fin r) ℤ_[p])ˣ

variable {r p : ℕ} [Fact p.Prime] {G : Set (Mat r)}

def inField : IntegralUnit r p →* Matrix (Fin r) (Fin r) ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).mapMatrix.toMonoidHom.comp (Units.coeHom _)

theorem points_iff (hG : RationalGroup G) (f : ℚ_[p] →+* ℂ) (T : Matrix (Fin r) (Fin r) ℚ_[p]) :
    T ∈ RationalLocus.points ℚ_[p] G ↔ T.map f ∈ G := by
  have hd : (T.map f).det ≠ 0 ↔ T.det ≠ 0 := by
    change (f.mapMatrix T).det ≠ 0 ↔ _
    rw [← RingHom.map_det,map_ne_zero]
  have he (q : MvPolynomial (Fin r × Fin r) ℚ) :
      f (MvPolynomial.eval₂ (algebraMap ℚ ℚ_[p]) (coordinates T) q) =
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) (coordinates (T.map f)) q := by
    rw [MvPolynomial.eval₂_comp_left,show f.comp (algebraMap ℚ ℚ_[p]) = algebraMap ℚ ℂ from Subsingleton.elim _ _]
    rfl
  have h : T ∈ RationalLocus.points ℚ_[p] G ↔ T.map f ∈ RationalLocus.points ℂ G := by
    simp only [RationalLocus.points,mem_setOf_eq,hd,← he,map_eq_zero]
  rwa [RationalLocus.complex_points G hG] at h

def group (hG : RationalGroup G) (p : ℕ) [Fact p.Prime] : Subgroup (IntegralUnit r p) where
  carrier := inField ⁻¹' RationalLocus.points ℚ_[p] G
  one_mem' := by
    obtain ⟨f⟩ := padic_complex_embedding p
    apply (points_iff hG f _).mpr
    change f.mapMatrix (inField 1) ∈ G
    rw [map_one,map_one]
    exact hG.one_mem
  mul_mem' {x y} hx hy := by
    obtain ⟨f⟩ := padic_complex_embedding p
    apply (points_iff hG f _).mpr
    change f.mapMatrix (inField (x*y)) ∈ G
    rw [map_mul,map_mul]
    exact hG.mul_mem _ ((points_iff hG f _).mp hx) _ ((points_iff hG f _).mp hy)
  inv_mem' {x} hx := by
    obtain ⟨f⟩ := padic_complex_embedding p
    let T := f.mapMatrix.toMonoidHom.comp (inField (r := r))
    apply (points_iff hG f _).mpr
    change T x⁻¹ ∈ G
    obtain ⟨S,hS,he,_⟩ := hG.inverse_mem (T x) ((points_iff hG f _).mp hx)
    have ht : T x⁻¹ = S := by rw [← mul_one (T x⁻¹),← he,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
    rwa [ht]

def representation (H : Subgroup (IntegralUnit r p)) : H →* Matrix (Fin r) (Fin r) ℤ_[p] :=
  (Units.coeHom _).comp H.subtype

private theorem near_one : ∀ᶠ t in 𝓝 (1 : ℚ_[p]), ‖t‖ = 1 := by
  filter_upwards [Metric.ball_mem_nhds (1 : ℚ_[p]) zero_lt_one] with t ht
  rw [Metric.mem_ball,dist_eq_norm] at ht
  exact (Padic.norm_eq_of_norm_sub_lt_right (z2 := 1) (by simpa using ht)).trans norm_one

theorem eventually_inField : ∀ᶠ A : Matrix (Fin r) (Fin r) ℚ_[p] in 𝓝 1, A ∈ range inField := by
  have he (i j : Fin r) : ∀ᶠ A : Matrix (Fin r) (Fin r) ℚ_[p] in 𝓝 1, ‖A i j‖ ≤ 1 := by
    have ht : Continuous (fun A : Matrix (Fin r) (Fin r) ℚ_[p] => A i j) := by fun_prop
    have h := ht.tendsto 1
    by_cases hij : i = j
    · rw [Matrix.one_apply,if_pos hij] at h
      exact (h.eventually near_one).mono fun _ hx => hx.le
    rw [Matrix.one_apply,if_neg hij] at h
    exact (h.eventually (Metric.ball_mem_nhds (0 : ℚ_[p]) zero_lt_one)).mono
      fun _ hx => (mem_ball_zero_iff.mp hx).le
  have hd : ∀ᶠ A : Matrix (Fin r) (Fin r) ℚ_[p] in 𝓝 1, ‖A.det‖ = 1 := by
    have h := (continuous_id.matrix_det.tendsto (1 : Matrix (Fin r) (Fin r) ℚ_[p]))
    simp only [id_eq,Matrix.det_one] at h
    exact h.eventually near_one
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (he i)),hd] with A hA hdet
  let B : Matrix (Fin r) (Fin r) ℤ_[p] := fun i j => ⟨A i j,hA i j⟩
  have hB : (algebraMap ℤ_[p] ℚ_[p]).mapMatrix B = A := rfl
  have hu : IsUnit B.det := by
    apply PadicInt.isUnit_iff.mpr
    change ‖algebraMap ℤ_[p] ℚ_[p] B.det‖ = 1
    rw [RingHom.map_det,hB,hdet]
  obtain ⟨g,hg⟩ := (Matrix.isUnit_iff_isUnit_det B).mpr hu
  exact ⟨g,(congrArg (algebraMap ℤ_[p] ℚ_[p]).mapMatrix hg).trans hB⟩

end
end ZilberPink.Coordinates.PadicLie
