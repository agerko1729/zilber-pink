import ZilberPink.MotionEnergy

/-!
# Holomorphic branches and smooth motions for nearby markings
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

open Cut Hermitian

variable {Y : Type*} [TopologicalSpace Y] {U : Set ℂ} (D : Punctures U Y)

theorem Punctures.analytic_branch (ho : IsOpen U) (i : Y) : AnalyticAt ℂ (D.branch i) (D.proj i) := by
  let g := fun j => (D.proj j).val
  have hg : IsOpenMap g := ho.isOpenMap_subtype_val.comp D.cover.isLocalHomeomorph.isOpenMap
  have he : ∀ᶠ t in 𝓝 (g i), DifferentiableAt ℂ (D.branch i) t := by
    apply hg.nhds_le i
    change ∀ᶠ j in 𝓝 i, DifferentiableAt ℂ (D.branch i) (g j)
    filter_upwards [eventually_eventually_nhds.mpr (D.germ i)] with j hj
    refine (D.diff j).congr_of_eventuallyEq ?_
    apply hg.nhds_le j
    change D.site =ᶠ[𝓝 j] fun t => D.branch i (D.proj t) at hj
    exact hj.symm.trans (D.germ j)
  obtain ⟨V,hV,hopen,hx⟩ := mem_nhds_iff.mp he
  have hf : DifferentiableOn ℂ (D.branch i) V := fun _ ht => (hV ht).differentiableWithinAt
  exact hf.analyticOnNhd hopen _ hx

variable {ι : Type*} [Fintype ι] {F : Type*} {Ω : ℂ → Type*} [∀ t, TopologicalSpace (Ω t)]
    {Z : ∀ t, FlatCover F (Ω t)} {p : ι → ℂ} {a : ℂ} {f : ℂ → ι → ℂ} (B : MotionBumps p)

theorem nearby_bumps (hq : f a = p) (hf : ContinuousAt f a)
    (hb : (Z a).base = (range p)ᶜ) (hh : ∀ᶠ t in 𝓝 a, Nearby (Z a) (Z t) p (f t)) :
    ∀ᶠ t in 𝓝 a, ∃ φ : MarkedMotion (Z a) (Z t), EqOn φ.forward.base (B.motion (f t)) (Z a).base := by
  obtain ⟨S,hS,L,hb',_⟩ := uniform_motion_differential B.compact_disks (fun _ _ => B.smooth.contDiffAt)
    (Eventually.of_forall fun t _ hz => B.outside t hz) B.at_center
  have ht : Tendsto f (𝓝 a) (𝓝 p) := hq ▸ hf.tendsto
  filter_upwards [ht.eventually hS,hh] with t ht h
  obtain ⟨φ,g,hφ,hg,he,hd⟩ := h
  obtain ⟨K,hK,hK'⟩ := exists_diffeomorphism (B.smooth_plane _) (hb' _ ht)
  have hEq : EqOn g K (Z a).baseᶜ := by
    rw [hb,compl_compl,hK]
    rintro _ ⟨i,rfl⟩
    rw [he,B.moves]
  obtain ⟨ψ,hψ,_⟩ := φ.marked_base hφ hg (hK.symm ▸ B.smooth_plane _) hK' hd (by rw [hK]; exact hb' _ ht) hEq
  exact ⟨ψ,fun _ _ => congrFun (hψ.trans hK) _⟩

end
end ZilberPink.Energy.Motion
