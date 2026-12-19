import ZilberPink.DirichletMoving

/-!
# The normalization of whole energy

The Hermitian density is sixteen times the density in the
definition of whole energy. A fixed positive scale does
not affect the distributional reciprocal sign.
-/

namespace ZilberPink.Energy.Characters

open Function Set MeasureTheory

theorem ReciprocalSign.of_scale {Ω : Type*} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {e : Ω → ℝ}
    {c : ℝ} (hc : 0 < c) (h : ReciprocalSign A (c • e)) : ReciprocalSign A e := by
  intro i f hf ht hs hp
  let u := Weak.reciprocal ∘ (c • e) ∘ (A.chart i).lift
  have he : Weak.reciprocal ∘ e ∘ (A.chart i).lift = c • u := by
    funext z
    simp only [u,comp_apply,Pi.smul_apply,smul_eq_mul,Weak.reciprocal,div_eq_mul_inv,mul_inv_rev]
    field_simp
  have hg (z : ℂ) : gradient (c • u) z = c • gradient u z := by
    unfold gradient
    rw [fderiv_const_smul_field,Pi.smul_apply,map_smul]
  rw [he]
  simp_rw [hg,map_smul,smul_eq_mul]
  rw [integral_const_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hc.le (h i f hf ht hs hp)

open PathCover Hermitian Cut Motion

variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q r : ℕ} (D : Family B q) {π : B → punctured P} (hc : IsCoveringMap π)
    (H : D.Branches π) (b : (D.sheets ℤ).Total) (hb : Positive (D.X b.proj) r b.label)

include H hb in
theorem Family.sign_of_raw_limits
    (h : ∀ i, Dirichlet.LocalLimits ((D.atlas b π hc).chart i).domain
      (fun z => 16 * D.energy b r (((D.atlas b π hc).chart i).lift z))) :
    ReciprocalSign (D.atlas b π hc) (D.energy b r) := by
  have he := D.regular_energy H b hb (D.atlas b π hc) (fun _ => rfl)
  apply ReciprocalSign.of_scale (show (0:ℝ) < 16 by norm_num)
  have hr : (D.atlas b π hc).Regular ((16:ℝ) • D.energy b r) :=
    he.comp fun _ => contDiffAt_const.mul contDiffAt_id
  exact reciprocalSign_of_local_limits hr (fun x => mul_pos (by norm_num) (D.energy_pos b r hb x)) h

end ZilberPink.Energy.Characters
