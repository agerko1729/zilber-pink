import ZilberPink.DirichletCriterionExhaustion
import ZilberPink.DirichletCriterionBranches

/-!
# A criterion on fixed covers for the sign of character energy

The deformations of punctures always exist locally. The
analytic input is smooth attainment of the Dirichlet
minimum along a sequence of transported round regions.
-/

namespace ZilberPink.Energy.Characters.Family

open Function Set Filter PathCover Cut Hermitian MeasureTheory
open scoped Topology
noncomputable section

variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q r : ℕ} (D : Family B q) {π : B → punctured P} (hc : IsCoveringMap π)
    (H : D.Branches π) (b : (D.sheets ℤ).Total) (hb : Positive (D.X b.proj) r b.label)

def HasRoundSolutions (r : ℕ) : Prop :=
  ∀ u : (D.system b).Total, ∃ ρ : (D.X u.proj).G →* Mat r, Realizes u.label.val ρ ∧
    ∃ U : Set ℂ, IsOpen U ∧ (π u.proj).val ∈ U ∧
      ∃ M : Dirichlet.Deformation U, D.MovesBranches H b u M ∧
        ∃ K : FlatMetric (D.X u.proj).cover ρ, IntegrableOn K.baseDensity (D.X u.proj).cover.base ∧
          ∃ R ε : ℝ, 0 < ε ∧ M.RoundSolutions K (D.X u.proj).P R ε

include hb in
theorem sign_of_round_solutions (h : D.HasRoundSolutions H b r) :
    ReciprocalSign (D.atlas b π hc) (D.energy b r) := by
  let T := D.atlas b π hc
  have he := D.regular_energy H b hb T (fun _ => rfl)
  apply ReciprocalSign.of_scale (show (0:ℝ) < 16 by norm_num)
  have hr : T.Regular ((16:ℝ) • D.energy b r) :=
    he.comp fun _ => contDiffAt_const.mul contDiffAt_id
  refine sign_of_stationary_approx hr (fun x => mul_pos (by norm_num) (D.energy_pos b r hb x)) ?_
  intro u
  obtain ⟨ρ,hρ,U,ho,hu,M,hM,K,hi,R,ε,hε,hs⟩ := h u
  have hU := ho.mem_nhds hu
  have hg := D.wholeEnergy_deformation hc H b hb u hU hM hρ
  let X := D.X u.proj
  letI : Nonempty (PathCover.Total X.w) := ⟨PathCover.point X.w⟩
  have hp : X.cover.base = (X.P : Set ℂ)ᶜ := rfl
  have hd := hs.minimizingExhaustion ho hp hi hε
  have ha := hd.stationaryApprox (fun s _ => M.deck (punctured_rightDeck X.P X.w) s)
    (fun s _ => M.punctures hp s)
  exact ⟨_,inter_mem hU hg,ha.mono inter_subset_left (fun _ hy => congrArg ((16:ℝ) * ·) hy.2.symm)⟩

include hb in
theorem exists_round_data (u : (D.system b).Total) :
    ∃ (ρ : (D.X u.proj).G →* Mat r) (U : Set ℂ), Realizes u.label.val ρ ∧ IsOpen U ∧ (π u.proj).val ∈ U ∧
      ∃ (M : Dirichlet.Deformation U) (K : FlatMetric (D.X u.proj).cover ρ),
        M.e (π u.proj) = Homeomorph.refl ℂ ∧ D.MovesBranches H b u M ∧
          IntegrableOn K.baseDensity (D.X u.proj).cover.base := by
  obtain ⟨ρ,hρ,⟨_,K,hi,_⟩,_⟩ := D.positive b r hb u
  obtain ⟨U,ho,hu,M,he,hm⟩ := D.exists_branch_deformation H b u
  exact ⟨ρ,U,hρ,ho,hu,M,K,he,hm,hi⟩

end
end ZilberPink.Energy.Characters.Family
