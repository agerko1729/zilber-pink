import ZilberPink.ACBPeripheral
import ZilberPink.HodgeCoordinates

/-!
# A disk lift to the generic period domain

The generic real domain is closed relative to
polarized flags. The polarized limit belongs
to that same domain in the reference marking.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter DomainQuotient Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange d)}
    (hΓ : V.monodromyGroup z ≤ Γ)

theorem project_hodgeDomain_eq_of_step {x : X} (γ : Path (M.point x) (M.point z))
    (B : V.hodgeDomain z) (he : ∀ q, step V.label B.val.val q = step V.label (V.transportedFrame γ).val q) :
    project B = V.hodgePeriodMap hΓ hs (M.point x) := by
  apply Subtype.ext
  apply PolarizedQuotient.forget_injective Γ
  change flagClass V.label Γ ⟨B.val.val,B.val.property.1⟩ = PolarizedQuotient.forget Γ (V.polarizedPeriodMap hΓ (M.point x))
  rw [V.forget_polarizedPeriodMap,M.value_point,V.chosenPeriodMap_eq_class hΓ γ]
  apply (flagClass_eq_iff ..).mpr
  refine ⟨1,Γ.one_mem,fun p => ?_⟩
  rw [RationalChange.one_l,show (1 : Mat d).mulVec = id from funext Matrix.one_mulVec,image_id]
  exact (he p).symm

include hs in
theorem limit_mem_hodgeDomain {F : ℂ → Mat d} (hf : ContinuousAt F 0)
    (h₀ : F 0 ∈ polarizedFrames V.weight V.label (V.Q z))
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F t ∈ frames (V.hodgeDomain z)) :
    ⟨F 0,h₀⟩ ∈ V.hodgeDomain z := by
  have hc : IsClosed (V.hodgeDomain z) := (V.rational_genericGroup hs z).isClosed_genericDomain
    (V.polarized z z (V.covers z)) (V.torus_subset_genericGroup z)
  obtain ⟨S,hS,hS'⟩ := isClosed_induced_iff.mp hc
  rw [← hS']
  change F 0 ∈ S
  apply hS.mem_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0))
  filter_upwards [he] with t ht
  obtain ⟨B,hB,hf⟩ := ht
  rw [← hS'] at hB
  rw [← hf]
  exact hB

theorem hodgePeriod_power_lift {p : ℂ} {r R : ℝ} {f : ℂ → X} {m : ℕ}
    (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hr : 0 < r) (hr' : r < R) (hm : 0 < m)
    (ht : (V.transportChange (ProjectiveModel.holomorphicTurn hf hr hr')).l ^ m = 1) :
    ∃ B : ℂ → V.hodgeDomain z, AnalyticAt ℂ (fun t => (B t).val.val) 0 ∧
      Polarized V.weight V.label (V.Q z) (B 0).val.val ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), project (B t) = V.hodgePeriodMap hΓ hs (M.point (f (powerDisk p r m t))) := by
  classical
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point (f (around p r 0))) (M.point z)
  obtain ⟨A,F,hA,ha,h₀,_,hF⟩ := V.holomorphicDisk_extension hf hr hr' hm ht γ
  let g := f ∘ powerDisk p r m
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∃ b : V.hodgeDomain z,
      b.val.val = F t ∧ project b = V.hodgePeriodMap hΓ hs (M.point (g t)) := by
    filter_upwards [hF,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 zero_lt_one)]
      with t ht hn hu
    obtain ⟨δ,hδ⟩ := (hA t hn (by simpa using hu)).1
    have hh : ∀ q, step V.label (F t) q = step V.label (V.transportedFrame δ).val q := by
      intro q
      rw [ht.2 q,flatFrame,← hδ]
      rfl
    obtain ⟨C,hC,hc⟩ := V.hodgeDomain_flagInvariant z _ ⟨_,V.transportedFrame_mem_hodgeDomain hs δ,rfl⟩ (F t) ht.1 hh
    refine ⟨⟨C,hC⟩,hc,V.project_hodgeDomain_eq_of_step hs hΓ δ _ ?_⟩
    exact fun q => (congrArg (fun B => step V.label B q) hc).trans (hh q)
  have hx := V.limit_mem_hodgeDomain hs ha.continuousAt h₀.mem_polarizedFrames
    (he.mono fun _ ⟨b,hb,_⟩ => ⟨b.val,b.property,hb⟩)
  let b₀ : V.hodgeDomain z := ⟨⟨F 0,h₀.mem_polarizedFrames⟩,hx⟩
  let B := fun t => if h : ∃ b : V.hodgeDomain z, b.val.val = F t then h.choose else b₀
  have hb (t : ℂ) (b : V.hodgeDomain z) (h : b.val.val = F t) : B t = b := by
    have he : ∃ b : V.hodgeDomain z, b.val.val = F t := ⟨b,h⟩
    exact (dif_pos he).trans (Subtype.ext (Subtype.ext (he.choose_spec.trans h.symm)))
  refine ⟨B,ha.congr ?_,by rw [hb 0 b₀ rfl]; exact h₀,?_⟩
  · filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht
    by_cases hn : t = 0
    · subst t
      rw [hb 0 b₀ rfl]
    obtain ⟨b,h,_⟩ := ht hn
    rw [hb t b h,h]
  filter_upwards [he] with t ht
  obtain ⟨b,h,h'⟩ := ht
  rw [hb t b h]
  exact h'

end ZilberPink.Coordinates.Variation
