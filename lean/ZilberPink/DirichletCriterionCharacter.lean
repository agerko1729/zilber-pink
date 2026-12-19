import ZilberPink.DirichletCriterionLimit
import ZilberPink.CharacterReference

/-!
# Dirichlet problems in a local marking of the character cover

The moving covers here use the based markings of the
character family. Their free deck action and finite set
of punctures follow from the path cover construction.
-/

namespace ZilberPink.Energy.Characters.Family

open Function Set Filter PathCover Cut Hermitian
open scoped Topology
noncomputable section

variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q r : ℕ} (D : Family B q) {π : B → punctured P} (hc : IsCoveringMap π)
    (H : D.Branches π) (b : (D.sheets ℤ).Total) (hb : Positive (D.X b.proj) r b.label)
    (A : PlaneAtlas (D.system b).Total)

theorem reference_rightDeck (u : (D.system b).Total) (s : ℂ) : RightDeck (D.reference b A u s) := by
  have hd := punctured_rightDeck (D.X u.proj).P (D.X u.proj).w
  by_cases h : s = A.proj u
  · rw [h,D.reference_center]
    exact hd
  rw [reference,if_neg h]
  exact ⟨hd.one,hd.mul,hd.free⟩

theorem reference_punctures (u : (D.system b).Total) (s : ℂ) :
    ∃ P : Finset ℂ, (D.reference b A u s).base = (P : Set ℂ)ᶜ := by
  classical
  by_cases h : s = A.proj u
  · rw [h,D.reference_center]
    exact ⟨(D.X u.proj).P,rfl⟩
  rw [reference,if_neg h]
  let e := D.homeo b A u s
  refine ⟨(D.X u.proj).P.image e,?_⟩
  change e '' (((D.X u.proj).P : Set ℂ)ᶜ) = _
  rw [image_compl_eq e.bijective,Finset.coe_image]

def HasDirichletFamilies (r : ℕ) : Prop :=
  ∀ u : (D.system b).Total, ∃ ρ : (D.X u.proj).G →* Mat r, Realizes u.label.val ρ ∧
    ∃ U ∈ 𝓝 (A.proj u), Dirichlet.MinimizingExhaustion (D.reference b A u) ρ U

include H hb in
theorem sign_of_minimizing_exhaustions (h : D.HasDirichletFamilies b (D.atlas b π hc) r) :
    ReciprocalSign (D.atlas b π hc) (D.energy b r) := by
  let T := D.atlas b π hc
  have he := D.regular_energy H b hb T (fun _ => rfl)
  apply ReciprocalSign.of_scale (show (0:ℝ) < 16 by norm_num)
  have hr : T.Regular ((16:ℝ) • D.energy b r) :=
    he.comp fun _ => contDiffAt_const.mul contDiffAt_id
  refine sign_of_stationary_approx hr (fun x => mul_pos (by norm_num) (D.energy_pos b r hb x)) ?_
  intro u
  obtain ⟨ρ,hρ,U,hU,hD⟩ := h u
  have hg := D.local_energy b T hb u ρ hρ
  have ha := hD.stationaryApprox (fun s _ => D.reference_rightDeck b T u s)
    (fun s _ => D.reference_punctures b T u s)
  exact ⟨_,inter_mem hU hg,ha.mono inter_subset_left (fun _ hy => congrArg ((16:ℝ) * ·) hy.2.symm)⟩

end
end ZilberPink.Energy.Characters.Family
