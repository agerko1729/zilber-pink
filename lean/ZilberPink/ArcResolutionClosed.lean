import ZilberPink.ArcResolutionCone

/-!
# Algebraicity from equations on the punctured unit polydisk
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel
open ArcResolution ComplexGerms
variable [Nonempty X] {A : Set X}

/-- The equations may give arbitrary answers on the deleted coordinate walls. -/
def TorusTest (M : ProjectiveModel X n) (A : Set X) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ f : Vec k → X,
    (∀ u ∈ Metric.ball 0 1, u ∈ torus k → M.AnalyticSource f u) →
      ∃ T : Set (Vec k), ZerosAt T 0 ∧ ∀ᶠ u in 𝓝[torus k] 0, f u ∈ A ↔ u ∈ T

theorem TorusTest.isClosed (ha : M.TorusTest A) (hr : Resolves)
    (hA : ∀ x ∉ A, M.Near x (fun y => y ∉ A)) : IsClosed A := by
  apply isClosed_of_analyticReach hA
  intro x hx
  apply analyticReach
  intro F hF hS
  obtain ⟨k,g,hg,h₀,hm,hq⟩ := exists_punctured_vector hr hx hF
    (mem_of_superset hS (M.coneOf_subset_repCone _))
  have hg₀ := hg 0 (Metric.mem_ball_self zero_lt_one)
  by_cases hk : k = 0
  · subst k
    have he : x ∈ M.coneOf A := by
      have hs : {x} ∈ (F : Filter _) := hm (show ∀ᶠ t in 𝓝[torus 0] 0, g t = x from
        Eventually.of_forall fun t => (congrArg g (Subsingleton.elim t 0)).trans h₀)
      obtain ⟨y,rfl,hy⟩ := Filter.nonempty_of_mem (inter_mem hs hS)
      exact hy
    exact ⟨0,g,hg₀,hm,Eventually.of_forall fun t => by rw [Subsingleton.elim t 0,h₀]; exact he⟩
  obtain ⟨T,hz,he⟩ := ha k (Nat.pos_of_ne_zero hk) (M.vectorPoint ∘ g) (by
    intro u hu ht
    exact M.vectorPoint_source (hg u hu) (((Metric.isOpen_ball.eventually_mem hu).and
      (open_torus.eventually_mem ht)).mono fun v hv => (hq v hv.1 hv.2).1) (hq u hu ht).2)
  apply hr.reaches_chart hg₀ hm hS hz
  filter_upwards [he,eventually_mem_nhdsWithin,nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)] with u hu ht hb
  exact (M.vectorPoint_mem (hq u hb ht).1 (hq u hb ht).2).trans hu

end ProjectiveModel
end
end ZilberPink.Coordinates
