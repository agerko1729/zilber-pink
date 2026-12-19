import ZilberPink.DirichletCriterionPlane

/-!
# Writing moving metrics in sheets of the reference cover
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Filter Set Hermitian Cut Function Metric
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {r : ℕ} {f : A → Mat r} {g : E → A} {x : E}

theorem MetricGerm.reparam (h : MetricGerm f (g x)) (hg : ContDiff ℝ ∞ g) : MetricGerm (f ∘ g) x := by
  refine MetricGerm.of_smooth ?_ ((hg.continuous.tendsto x).eventually h.positive)
  filter_upwards [(hg.continuous.tendsto x).eventually h.smooth] with y hy
  exact hy.comp y hg.contDiffAt

theorem MetricGerm.congr {f h : E → Mat r} (hf : MetricGerm f x) (hh : h =ᶠ[𝓝 x] f) :
    MetricGerm h x := by
  refine MetricGerm.of_smooth ?_ ?_
  · filter_upwards [hf.smooth,eventually_eventually_nhds.mpr hh] with y hy he
    exact hy.congr_of_eventuallyEq he
  filter_upwards [hh,hf.positive] with y hy hp
  rwa [hy]

variable {F Ω : Type*} [TopologicalSpace Ω] {X : FlatCover F Ω}

theorem exists_sheet_at (p : Ω) : ∃ S : Sheet X, X.z p ∈ S.region ∧ S.lift (X.z p) = p := by
  obtain ⟨R,hR,hi⟩ := nhds_basis_closedBall.mem_iff.mp (X.open_base.mem_nhds (X.proj p).property)
  let D : Disk := ⟨X.z p,R,hR⟩
  obtain ⟨L,hL⟩ := exists_diskLift (D := D) (p := p) X.cover hi rfl
  let S : Sheet X := ⟨ball (X.z p) R,isOpen_ball,L.lift,L.cont.continuousOn,
    fun z hz => L.proj z (ball_subset_closedBall hz)⟩
  exact ⟨S,mem_ball_self hR,hL⟩

theorem exists_center_sheets [Nonempty Ω] (X : FlatCover F Ω) :
    ∃ S : ℂ → Sheet X, ∀ z ∈ X.base, z ∈ (S z).region := by
  have h (z : ℂ) : ∃ S : Sheet X, z ∈ X.base → z ∈ S.region := by
    by_cases hz : z ∈ X.base
    · obtain ⟨p,hp⟩ := X.onto ⟨z,hz⟩
      obtain ⟨S,hS,_⟩ := exists_sheet_at (X := X) p
      have he : X.z p = z := congrArg Subtype.val hp
      exact ⟨S,fun _ => he ▸ hS⟩
    obtain ⟨S,_,_⟩ := exists_sheet_at (X := X) (Classical.choice ‹Nonempty Ω›)
    exact ⟨S,fun h => (hz h).elim⟩
  choose S hS using h
  exact ⟨S,hS⟩

theorem change_sheet {S T : Sheet X} {z : ℂ} (hs : z ∈ S.region) (ht : z ∈ T.region) :
    ∃ a : F, T.lift =ᶠ[𝓝 z] X.deck a ∘ S.lift := by
  have hu := T.proj z ht
  obtain ⟨a,ha⟩ := S.exists_label (hu.symm ▸ hs)
  have hc := (T.cont z ht).continuousAt (T.open_region.mem_nhds ht)
  refine ⟨a,?_⟩
  filter_upwards [hc.eventually ha.nearby,T.open_region.mem_nhds ht] with w hw he
  have h := hw.2
  rw [T.proj w he] at h
  exact h.symm

def moveSheet (S : Sheet X) (e : ℂ ≃ₜ ℂ) : Sheet (moveCover X e) where
  region := e '' S.region
  open_region := e.isOpenMap _ S.open_region
  lift := S.lift ∘ e.symm
  cont := S.cont.comp e.symm.continuous.continuousOn (fun _ ⟨x,hx,he⟩ => by rwa [← he,e.symm_apply_apply])
  proj := by
    rintro _ ⟨x,hx,rfl⟩
    rw [moveCover_z,Function.comp_apply,e.symm_apply_apply,S.proj x hx]

end
end ZilberPink.Energy.Dirichlet
