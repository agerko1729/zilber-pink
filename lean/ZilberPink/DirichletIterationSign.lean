import ZilberPink.DirichletIterationApprox
import ZilberPink.DirichletIterationStart
import ZilberPink.DirichletCriterionFamily

/-!
# Reciprocal character energy on holomorphic families of punctures
-/

namespace ZilberPink.Energy

open Function Filter Set Cut Hermitian MeasureTheory
open scoped Topology
noncomputable section

namespace Dirichlet.Deformation

open Weighted

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] [Nonempty Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U W : Set ℂ} (B : Deformation U)
    {P : Finset ℂ} (hp : X.base = (P : Set ℂ)ᶜ) {L : FlatMetric X ρ}
    (hi : IntegrableOn L.baseDensity X.base) {e : ℂ → ℝ}

include hp hi in
theorem approxSteps (ho : IsOpen U) (hw : IsCompact W) (hu : W ⊆ U)
    (he : ContinuousOn e W) (heq : ∀ t ∈ W, e t = 16*wholeEnergy (B.covers X t) ρ) (c : ℂ) :
    ApproxSteps W e c := by
  rcases W.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0,fun ε hε => ⟨ε,⟨hε,le_rfl⟩,fun _ _ => 0,fun _ => ⟨continuous_const,by simp⟩,?_,by simp⟩⟩
    simpa using hε.le
  obtain ⟨M,hM⟩ := hw.exists_bound_of_continuousOn he
  have h := fun ε hε => B.exists_seed hp hi ho hw hu hne he heq (fun t ht => (le_abs_self _).trans (hM t ht))
    (show 0 < ε from hε)
  exact approxSteps_of_seeds ho hw hu heq h c

include hp hi in
theorem variation_distribution (ho : IsOpen U) (he : ContinuousOn e U)
    (heq : ∀ t ∈ U, e t = 16*wholeEnergy (B.covers X t) ρ) : Distribution U e := by
  refine distribution_of_steps ho he ?_ (fun K hK hU c =>
    B.approxSteps hp hi ho hK hU (he.mono hU) (fun t ht => heq t (hU ht)) c)
  intro t ht
  rw [heq t ht]
  exact mul_nonneg (by norm_num) (wholeEnergy_nonneg ⟨_,B.reference L t,B.integrable hi t,rfl⟩)

end Dirichlet.Deformation

namespace Characters.Family

open PathCover

variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q r : ℕ} (D : Family B q) {π : B → punctured P} (hc : IsCoveringMap π)
    (H : D.Branches π) (b : (D.sheets ℤ).Total) (hb : Positive (D.X b.proj) r b.label)

include H hb in
theorem reciprocalSign : ReciprocalSign (D.atlas b π hc) (D.energy b r) := by
  let T := D.atlas b π hc
  have he := D.regular_energy H b hb T (fun _ => rfl)
  apply ReciprocalSign.of_scale (show (0:ℝ) < 16 by norm_num)
  have hr : T.Regular ((16:ℝ) • D.energy b r) :=
    he.comp fun _ => contDiffAt_const.mul contDiffAt_id
  refine sign_of_mesh_comparisons hr (fun x => mul_pos (by norm_num) (D.energy_pos b r hb x)) ?_
  intro u
  obtain ⟨ρ,U,hρ,ho,hu,M,L,_,hM,hi⟩ := D.exists_round_data H b hb u
  have hU := ho.mem_nhds hu
  have hg := D.wholeEnergy_deformation hc H b hb u hU hM hρ
  let X := D.X u.proj
  letI : Nonempty (PathCover.Total X.w) := ⟨PathCover.point X.w⟩
  have hp : X.cover.base = (X.P : Set ℂ)ᶜ := rfl
  exact ⟨_,inter_mem hU hg,fun K hK hsub c => M.approxSteps hp hi ho hK (hsub.trans inter_subset_left)
    (hr.continuous.comp (T.chart u).cont).continuousOn (fun t ht => congrArg ((16:ℝ) * ·) (hsub ht).2) c⟩

end Characters.Family

end
end ZilberPink.Energy
