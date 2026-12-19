import ZilberPink.ZCSheets
import ZilberPink.ZCDepth
import ZilberPink.ZCLocal

/-!
# The equivariant metric on an end
-/

namespace ZilberPink.Energy.Hermitian.EndSheets

open Set Matrix
open scoped Matrix.Norms.Elementwise ComplexOrder

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}
    {r : ℕ} {ρ : F →* Mat r} {c : ℂ} {U : Set ℂ} (D : EndSheets X c U)
    (P : Peripheral (ρ D.a)) {p : Ω}

theorem form_chart (hp : X.z p ∈ U) :
    ∃ (g : ℂ → ℝ) (a : F), D.form P p = pull (ρ a) ∘ (fun z => P.model (depth c z) (g z)) ∧
      ContDiffAt ℝ 1 g (X.z p) ∧ g (X.z p) ∈ Icc 0 1 ∧ ‖fderiv ℝ g (X.z p)‖ ≤ D.B / ‖X.z p - c‖ := by
  by_cases hs : X.z p ∈ D.S.region
  · refine ⟨fun _ => 0, D.S.index p, D.form_first P hs, contDiffAt_const, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [fderiv_const_apply, norm_zero]
    exact div_nonneg D.pos.le (norm_nonneg _)
  have ht : X.z p ∈ D.T.region := (D.cover.symm ▸ hp).resolve_left hs
  exact ⟨D.v, D.T.index p, D.form_second P hs, D.smooth _ ht, D.bounds _ ht⟩

theorem form_pos (hp : X.z p ∈ U) : (D.form P p (X.z p)).PosDef := by
  obtain ⟨g, a, he, _, hg, _⟩ := D.form_chart P hp
  rw [he]
  have hpos := P.pos_model (zero_lt_one.trans_le (depth_one_le c (X.z p))) hg
  exact hpos.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr ((Group.isUnit a).map ρ))

theorem form_smooth (hc : c ∉ U) (hp : X.z p ∈ U) : ContDiffAt ℝ 1 (D.form P p) (X.z p) := by
  obtain ⟨g, a, he, hg, _⟩ := D.form_chart P hp
  have hv : X.z p ≠ c := fun he => hc (he ▸ hp)
  rw [he]
  exact (pull _).contDiff.contDiffAt.comp _ (P.model_smooth.contDiffAt.comp _ ((depth_smooth hv).prodMk hg))

noncomputable def field (hd : RightDeck X) (hc : c ∉ U) : LocalMetric X ρ U where
  H := D.form P
  pos _ h := D.form_pos P h
  smooth _ h := D.form_smooth P hc h
  agrees _ h := D.form_agrees P hd h
  deck a _ h := D.form_deck P hd h a

end ZilberPink.Energy.Hermitian.EndSheets
