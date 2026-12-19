import ZilberPink.RiemannArithmeticModel
import ZilberPink.RiemannInterpolationRatio
import ZilberPink.ParameterClopenCover

namespace ZilberPink.RiemannCover.Model.Conjugate

open Set Function Filter
open scoped Topology
noncomputable section

open MvPolynomial PathCover
variable {P Q : Finset ℂ} {n : ℕ} {M : Model P n} {N : Model Q n} {σ : ℂ ≃+* ℂ}
    (c : M.Conjugate σ N)

private theorem open_preimage {U : Set N.Ω} (hU : IsClopen U) : IsOpen (c.map ⁻¹' U) := by
  classical
  let f (y : N.Ω) := if y ∈ U then (1:ℂ) else 0
  have hf : N.S.Controlled f := by
    refine ⟨fun y => ?_,Grows.of_bound (C := 1) (N := 0) (fun y => by unfold f; split <;> simp)⟩
    let L := N.S.A.chart y
    have ht : Tendsto L.lift (𝓝 (N.π y).val) (𝓝 y) := by
      simpa only [L.recover (N.S.A.mem y)] using L.cont.tendsto (N.S.A.proj y)
    refine (analyticAt_const (v := f y)).congr ?_
    by_cases hy : y ∈ U
    · filter_upwards [ht.eventually (hU.2.eventually_mem hy)] with t ht
      change f y = f (L.lift t)
      simp [f,hy,ht]
    filter_upwards [ht.eventually (hU.1.isOpen_compl.eventually_mem hy)] with t ht
    change f y = f (L.lift t)
    change L.lift t ∉ U at ht
    simp [f,hy,ht]
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  change c.map x ∈ U at hx
  obtain ⟨p,q,hq,he⟩ := N.S.ratio N.F.pos_inj N.F.controlled_pos (X 0)
    (by simp [Sheets.CoordinatesOn.pos]) hf (c.map x)
  let a := p.map σ.symm.toRingHom
  have ha (y : M.Ω) : eval (M.F.pos y) a = σ.symm (eval (N.F.pos (c.map y)) p) := by
    have hv := (MvPolynomial.map_eval σ.symm.toRingHom (N.F.pos (c.map y)) p).symm
    change eval (σ.symm ∘ N.F.pos (c.map y)) a = _ at hv
    rwa [← c.symm.pos,c.symm_map] at hv
  have hn : eval (M.F.pos x) a ≠ 0 := by
    rw [ha,he,show f (c.map x) = 1 by simp [f,hx],one_mul]
    exact (map_ne_zero σ.symm).mpr hq
  filter_upwards [(a.continuous_eval.comp M.F.cont).continuousAt.eventually_ne hn] with y hy
  change c.map y ∈ U
  by_contra hm
  apply hy
  change eval (M.F.pos y) a = 0
  rw [ha,he,show f (c.map y) = 0 by simp [f,hm],zero_mul,map_zero]

theorem clopen_preimage {U : Set N.Ω} (hU : IsClopen U) : IsClopen (c.map ⁻¹' U) :=
  ⟨isOpen_compl_iff.mp (open_preimage c hU.compl),open_preimage c hU⟩

/-- Conjugation respects path components without any continuity
assumption on the field automorphism. -/
theorem joined {x y : M.Ω} (h : Joined x y) : Joined (c.map x) (c.map y) := by
  letI := (isOpen_punctured Q).locPathConnectedSpace
  letI := Energy.Characters.Equation.path_local N.S.cover.isLocalHomeomorph
  exact (c.clopen_preimage (IsClopen.pathComponent (c.map x))).connectedComponent_subset
    (Joined.refl (c.map x)) (pathComponent_subset_component x h)

include c in
theorem pathConnected [ConnectedSpace M.Ω] : PathConnectedSpace N.Ω := by
  letI := (isOpen_punctured P).locPathConnectedSpace
  letI := Energy.Characters.Equation.path_local M.S.cover.isLocalHomeomorph
  letI : PathConnectedSpace M.Ω := PathConnectedSpace.of_locPathConnectedSpace
  refine ⟨⟨c.map (Classical.arbitrary M.Ω)⟩,fun x y => ?_⟩
  simpa using c.joined (PathConnectedSpace.joined (c.symm.map x) (c.symm.map y))

end
end ZilberPink.RiemannCover.Model.Conjugate
