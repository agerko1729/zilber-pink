import ZilberPink.DirichletCriterionBumps
import ZilberPink.DirichletCriterionCharacter
import ZilberPink.MarkingHomotopyEnergy

/-!
# A holomorphic deformation for the character energy
-/

namespace ZilberPink.Energy.Characters.Family

open Function Set Filter PathCover Cut Hermitian
open scoped Topology
noncomputable section

variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q r : ℕ} (D : Family B q) {π : B → punctured P} (hc : IsCoveringMap π)
    (H : D.Branches π) (b : (D.sheets ℤ).Total) (hb : Positive (D.X b.proj) r b.label)
    (u : (D.system b).Total)

def MovesBranches {U : Set ℂ} (M : Dirichlet.Deformation U) : Prop :=
  ∀ s ∈ U, ∀ j, M.e s (D.sites u.proj j) = H.F u.proj j s

theorem exists_branch_deformation :
    ∃ U : Set ℂ, IsOpen U ∧ (π u.proj).val ∈ U ∧ ∃ M : Dirichlet.Deformation U,
      M.e (π u.proj) = Homeomorph.refl ℂ ∧ D.MovesBranches H b u M := by
  let f := fun s i => H.F u.proj i s
  obtain ⟨N⟩ := exists_motionBumps (D.sites u.proj).injective
  have hf : AnalyticAt ℂ f (π u.proj) := AnalyticAt.pi (H.analytic _)
  have hi : f (π u.proj) = D.sites u.proj := funext (H.center D _)
  obtain ⟨U,ho,hx,M,hm⟩ := Dirichlet.exists_deformation N hf hi
  refine ⟨U,ho,hx,M,?_,?_⟩
  · have ht := hm _ hx
    rw [hi,N.at_center] at ht
    exact Homeomorph.ext fun z => congrFun ht z
  intro s hs i
  rw [hm s hs,N.moves]

include hb in
theorem wholeEnergy_deformation {U : Set ℂ} {M : Dirichlet.Deformation U}
    (hu : U ∈ 𝓝 (π u.proj).val) (hm : D.MovesBranches H b u M)
    {ρ : (D.X u.proj).G →* Mat r} (hρ : Realizes u.label.val ρ) :
    D.energy b r ∘ ((D.atlas b π hc).chart u).lift =ᶠ[𝓝 (π u.proj).val]
      fun t => wholeEnergy (M.covers (D.X u.proj).cover t) ρ := by
  let A := D.atlas b π hc
  let C := D.chart u.proj
  have he := D.chart_lift b A u
  have hp := (D.system b).continuous_proj.continuousAt.tendsto.comp he
  filter_upwards [hu,he.eventually (D.energy_germ b r hb u ρ hρ),hp.eventually (H.germ _),
    (A.chart u).open_domain.eventually_mem ((A.chart u).project (A.mem u))] with t ht hE hF hj
  let y := ((A.chart u).lift t).proj
  obtain ⟨k,hk⟩ := hE
  let e := (C.e y k).map
  have hxy : (π y).val = t := (A.chart u).proj t hj
  have hh : EqOn e (M.e t) (D.X u.proj).cover.baseᶜ := by
    change EqOn _ _ (((D.X u.proj).P : Set ℂ)ᶜ)ᶜ
    rw [compl_compl,← D.cover]
    rintro _ ⟨i,rfl⟩
    exact (C.values y k i).trans ((hF i).trans ((congrArg _ hxy).trans (hm t ht i).symm))
  exact hk.trans (wholeEnergy_moveCover_eq _ _ ((C.smooth y k).differentiable one_ne_zero)
    ((M.smooth t).differentiable (by simp)) (C.small y k) (M.bound t) hh)

end
end ZilberPink.Energy.Characters.Family
