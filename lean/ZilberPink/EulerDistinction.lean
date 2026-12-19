import ZilberPink.EulerTests

/-!
# Differential and monodromy realizations with distinct finite pole sets
-/

namespace ZilberPink.Legendre.Parameter

open Set Coordinates AffineLine Fuchsian
noncomputable section

variable {P : Finset ℂ} {A B : Parameter (model P)} {a b c d : ℂ}
    (hA : A.LinearEnds a b) (hB : B.LinearEnds c d)
    (hne : ({a,b} : Finset ℂ) ≠ {c,d})

private theorem linear_apply (x : Space P) (h : A.LinearEnds a b) :
    A.f x = (b-a)⁻¹ * coord x + (-a/(b-a)) := by
  rw [h.2 x,linearCoord]
  ring

theorem LinearEnds.affine (h : A.LinearEnds a b) : A.Affine :=
  ⟨(b-a)⁻¹,-a/(b-a),inv_ne_zero (sub_ne_zero.mpr h.1.symm),fun x => linear_apply x h⟩

theorem linearEnds_of_affine {m n : ℂ} (hm : m ≠ 0) (hf : ∀ x, A.f x = m * coord x + n) :
    A.LinearEnds (-n/m) ((1-n)/m) := by
  have he : (1-n)/m - (-n/m) = m⁻¹ := by ring
  refine ⟨(sub_ne_zero.mp (he.symm ▸ inv_ne_zero hm)).symm,fun x => ?_⟩
  rw [hf,linearCoord,he,div_inv_eq_mul]
  field_simp
  ring

private theorem linear_branches (h : a ≠ b) : branches (b-a)⁻¹ (-a/(b-a)) = {a,b} := by
  have hn := sub_ne_zero.mpr h.symm
  have ha : -(-a/(b-a))/(b-a)⁻¹ = a := by field_simp
  have hb : (1-(-a/(b-a)))/(b-a)⁻¹ = b := by field_simp; ring
  rw [branches,ha,hb]

include hA hB hne in
theorem loop_of_distinct_ends (x : Space P) : A.variation.HasUnipotentLoop B.variation x := by
  apply loop_of_distinct_branches (inv_ne_zero (sub_ne_zero.mpr hA.1.symm)) (fun y => linear_apply y hA)
    (inv_ne_zero (sub_ne_zero.mpr hB.1.symm)) (fun y => linear_apply y hB) _ x
  rwa [linear_branches hA.1,linear_branches hB.1]

variable (hP : ∀ t ∈ P, IsAlgebraic ℚ t) {x : Space P} (hx : IsAlgebraic ℚ (planePoint x).val)
    (D : (A.variation.directSum B.variation rfl).MonodromySplit (smooth P) x)

include hA hB hne in
theorem realization_of_distinct_ends :
    D.s = 6 ∧ HasAdjoint hP hx D ∧ LogarithmicEnds P (movingSystem D.E a b c d) ∧
      Equivariant P (movingSystem D.E a b c d) ∧
      ∃ (C : Realization D.moving.variation (movingSystem D.E a b c d)) (F : Mat D.s),
        C.bracket (D.E.br ℂ) = (fun _ => D.E.br ℂ) ∧ F.det ≠ 0 ∧ (∀ i j, IsAlgebraic ℚ (F i j)) ∧
        ∀ u p, C.filtration u p = step D.moving.variation.label F p := by
  have hL := loop_of_distinct_ends hA hB hne x
  have hR := loop_of_distinct_ends hB hA hne.symm x
  have hr := A.variation.independent_unipotent_moving B.variation rfl (smooth P) (sdim_whole P).le hL hR D
  have ha := movingRealization_arithmetic hA hB hL hR D (hP _ hA.poles.1) (hP _ hA.poles.2)
    (hP _ hB.poles.1) (hP _ hB.poles.2)
  obtain ⟨F,hF⟩ := movingRealization_flag hA hB hL hR D
  exact ⟨hr.1,hA.affine.hasAdjoint_pair hP hx hB.affine D,ha.1,ha.2.1,movingRealization hA hB hL hR D,F,
    movingRealization_bracket hA hB hL hR D,hF⟩

end
end ZilberPink.Legendre.Parameter
