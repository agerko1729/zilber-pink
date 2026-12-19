import ZilberPink.ABNComparison

/-!
# Heights of the generic group transported through a given point
-/

namespace ZilberPink.Coordinates.Variation

open Tensor Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (x : X)

include hs in
theorem polynomial_intrinsicHeight_real :
    ∃ C N : ℕ, ∀ (B : Mat r) (U : ℝ), Polarized V.weight V.label (V.Q x) B → 1 ≤ U →
      (∀ i, (weilForm V.weight V.label (V.Q x) B i i).re ≤ U) →
      ∀ (Z : Subvariety X) (v : X), v ∈ (Z : Set X) → V.dimPointLie v = V.data.g Z →
      ∀ e : RationalChange r, e.integral →
      (∀ s t, pairing (V.Q x) (e.l.mulVec s) (e.l.mulVec t) = pairing (V.Q v) s t) →
      pointGroup V.weight V.label B ⊆ e.act '' V.markedGroup v v →
      let b := pointBasisHeight V.weight V.label (e.l * V.H v v)
      (b : ℝ) ≤ C * U^N * V.intrinsicHeight Z ∧ V.intrinsicHeight Z ≤ C * b := by
  obtain ⟨C,N,h⟩ := V.polynomial_intrinsicHeight hs x
  refine ⟨C*2^N,N,fun B U hB hU hb Z v hv hm e he hp hg => ?_⟩
  let A := ⌈U⌉₊
  have hA : U ≤ (A : ℝ) := Nat.le_ceil U
  have ha : 1 ≤ A := by exact_mod_cast hU.trans hA
  have ha' : (A : ℝ) ≤ 2*U := (Nat.ceil_lt_add_one (zero_le_one.trans hU)).le.trans (by linarith)
  obtain ⟨h₁,h₂⟩ := h B A hB ha (fun i => (hb i).trans hA) Z v hv hm e he hp hg
  refine ⟨(Nat.cast_le.mpr h₁).trans ?_,h₂.trans (Nat.mul_le_mul_right _ (le_mul_of_one_le_right' (one_le_pow₀ (by decide))))⟩
  push_cast
  rw [mul_assoc (C : ℝ) (2^N),← mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha' N)
    (by positivity)) (by positivity)

include hs in
theorem polynomial_transported_height :
    ∃ C N : ℕ, ∀ (y : X) (γ : Path (M.point y) (M.point x)) (U : ℝ), 1 ≤ U →
      (∀ i, (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤ U) →
      ∀ (Z : Subvariety X) (v : X), y ∈ (Z : Set X) → v ∈ (Z : Set X) → V.dimPointLie v = V.data.g Z →
      ∃ δ : Path (M.point v) (M.point y), Set.range δ ⊆ M.value ⁻¹' (Z : Set X) ∧
        pointGroup V.weight V.label (V.transportedFrame γ).val ⊆
          pointGroup V.weight V.label (V.transportedFrame (δ.trans γ)).val ∧
        let b := pointBasisHeight V.weight V.label (V.transportedFrame (δ.trans γ)).val
        (b : ℝ) ≤ C * U^N * V.intrinsicHeight Z ∧ V.intrinsicHeight Z ≤ C * b := by
  obtain ⟨C,N,h⟩ := V.polynomial_intrinsicHeight_real hs x
  refine ⟨C,N,fun y γ U hU hb Z v hy hv hm => ?_⟩
  obtain ⟨δ,hδ,hg⟩ := V.groupPath_to_maximal_smooth hs hy hv hm
  let η := δ.symm.trans γ
  have hr : V.transportChange δ.symm = (V.transportChange δ).reverse :=
    RationalChange.eq_of_left_eq (V.transportChange_symm_l δ)
  have hi : pointGroup V.weight V.label (V.transportedFrame γ).val ⊆ (V.transportChange η).act '' V.markedGroup v v := by
    rw [V.pointGroup_transportedFrame]
    rintro _ ⟨T,hT,rfl⟩
    refine ⟨_,hg hT,?_⟩
    rw [show η = δ.symm.trans γ from rfl,V.transportChange_trans,RationalChange.comp_act,hr,RationalChange.reverse_act]
  refine ⟨δ.symm,by rwa [Path.symm_range],?_,?_⟩
  · rwa [V.pointGroup_transportedFrame η]
  exact h _ U (V.polarized_transportedFrame γ) hU hb Z v hv hm _ (V.transportChange_integral η)
    (V.transportChange_isometry η) hi

end
end ZilberPink.Coordinates.Variation
