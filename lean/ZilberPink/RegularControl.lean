import ZilberPink.ArcSheet
import ZilberPink.GroupTransport
import ZilberPink.ProjectiveArc

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {Y : Subvariety X} {x y i : X} {E : Set X}

/-- Within one marking, containment transports along a path in that marking. -/
theorem groupPath_of_joinedIn (h : JoinedIn (M.value ⁻¹' ((Y : Set X) ∩ V.patch i)) (M.point x) (M.point y))
    (hg : V.markedGroup i x ⊆ V.markedGroup i y) : V.GroupPath Y x y := by
  obtain ⟨γ, hγ⟩ := h
  have hx : x ∈ V.patch i := by simpa only [Path.source, ProjectiveModel.value_point] using (hγ 0).2
  have hy : y ∈ V.patch i := by simpa only [Path.target, ProjectiveModel.value_point] using (hγ 1).2
  refine ⟨γ, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (hγ t).1
  · intro A hA
    rw [V.transportChange_in γ (fun t => (hγ t).2) hx hy, RationalChange.comp_act]
    exact (V.transition (V.covers y) hy).maps_group (V.compatibility y i y (V.covers y) hy)
      (hg ((V.transition hx (V.covers x)).maps_group (V.compatibility i x x hx (V.covers x)) hA))

/-- A group attained arbitrarily close to the center of a local plot
controls the relative germs at both points. -/
theorem local_control (A : M.LocalPlot (Y : Set X) x d) (hi : x ∈ V.patch i)
    {N : X → Prop} (hN : M.Near x N) :
    ∃ y ∈ (Y : Set X), N y ∧ ∃ hyi : y ∈ V.patch i,
      V.GroupGerm Y i (V.markedGroup i y) x ∧ V.GroupGerm Y i (V.markedGroup i y) y ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (lieSpace (V.markedGroup_rational hyi)) =
        V.pointOrbitRank y ∧
      JoinedIn (M.value ⁻¹' ((Y : Set X) ∩ V.patch i)) (M.point x) (M.point y) := by
  obtain ⟨ε, he, u, _, hb, hd, hn⟩ := V.exists_generic_local_group A hi
  let B := Metric.ball (0 : Vec d) ε
  have hnear : M.Near x (fun z => N z ∧ V.GroupGerm Y i (V.markedGroup i (A.g u)) z) :=
    hN.and hn.near
  have ht : ∀ᶠ t in 𝓝 0, N (A.g t) ∧ V.GroupGerm Y i (V.markedGroup i (A.g u)) (A.g t) :=
    A.plot.eventually_of_near (P := fun z => N z ∧ V.GroupGerm Y i (V.markedGroup i (A.g u)) z)
      (by rwa [A.center])
  obtain ⟨δ, hp, hsub⟩ := Metric.mem_nhds_iff.mp
    (ht.and (A.plot.eventually_plot.and (Metric.ball_mem_nhds (0 : Vec d) he)))
  let U := Metric.ball (0 : Vec d) δ
  have h₀ : (0 : Vec d) ∈ U := Metric.mem_ball_self hp
  obtain ⟨v, hv, hvU⟩ := hd.exists_mem_open
    (show IsOpen {v : B | v.val ∈ U} from Metric.isOpen_ball.preimage continuous_subtype_val)
    ⟨⟨0, Metric.mem_ball_self he⟩, h₀⟩
  change V.markedGroup i (A.g v) = V.markedGroup i (A.g u) at hv
  have hpatch (t) (h : t ∈ U) : A.g t ∈ V.patch i := (hb t (hsub h).2.2).2.1
  have hplot (t) (h : t ∈ U) : M.Plot (fun s => A.g (t + s)) := (hsub h).2.1
  have hg (t) (h : t ∈ U) : V.GroupGerm Y i (V.markedGroup i (A.g v)) (A.g t) := by
    rw [hv]
    exact (hsub h).1.2
  have hG := V.markedGroup_rational (hpatch v hvU)
  refine ⟨A.g v, (hb _ v.property).1, (hsub hvU).1.1, hpatch v hvU,
    by simpa only [A.center] using hg 0 h₀, hg v hvU, ?_, ?_⟩
  · have hT (t) (h : t ∈ U) : hodgeTorus V.weight V.label (V.H i (A.g t)) ⊆ V.markedGroup i (A.g v) :=
      (torus_le_pointGroup _ _ _).trans ((hg t h).self (hb t (hsub h).2.2).1).2
    have hc : ContinuousTorus V.weight V.label (V.H i ∘ A.g) U := fun z _ k l =>
      (V.torusOperator_analyticOnNhd hplot hpatch z k l).continuousOn
    have hr := orbit_constant (Metric.isConnected_ball hp).isPreconnected hc
      (fun t h => (V.polarized i _ (hpatch t h)).basis) hG hT h₀ hvU
    simp only [Function.comp_apply, A.center] at hr
    exact hr.trans (V.chart_orbitRank (hpatch v hvU)).symm
  · have hpath := ((convex_ball (0 : Vec d) δ).isPathConnected ⟨0, h₀⟩).joinedIn 0 h₀ v hvU
    have hj := hpath.map_continuousOn (ProjectiveModel.continuousOn_point_of_plots hplot)
    simp only [Function.comp_apply, A.center] at hj
    refine hj.mono ?_
    rintro _ ⟨t, h, rfl⟩
    exact ⟨(hb _ (hsub h).2.2).1, hpatch t h⟩

variable [IrreducibleSpace X]

/-- A regular point controls the initial flag, even at a singular center.
The group bound holds on a sheet accumulating there and transports along
a path inside the subvariety. -/
theorem regular_control (hs : M.Smooth) (hx : x ∈ (Y : Set X)) (hi : x ∈ V.patch i)
    (hE : IsClosed E) (hn : ¬ (Y : Set X) ⊆ E)
    (hreg : ∀ y ∈ (Y : Set X), y ∉ E → Nonempty (M.ImmersedPlot Y y (Order.height Y).toNat)) :
    ∃ y ∈ (Y : Set X), y ∉ E ∧ ∃ hyi : y ∈ V.patch i, V.markedGroup i x ⊆ V.markedGroup i y ∧
      Filtered.rank (parabolicSpace V.label (V.H i x)) (lieSpace (V.markedGroup_rational hyi)) =
        V.pointOrbitRank y ∧
      M.point x ∈ closure (V.orbitSheet Y i (V.markedGroup i y) E) ∧
      V.GroupPath Y x y ∧ V.GroupGerm Y i (V.markedGroup i y) y := by
  obtain ⟨u, hu, hu₀, hh⟩ := M.exists_arc_diff hE hn hx (V.openPatch i x hi)
  have hy (t) (h : t ∈ Icc (0 : ℝ) 1) : u t ∈ (Y : Set X) ∩ V.patch i := by
    rcases h.1.eq_or_lt with rfl | ht
    · rw [hu₀]
      exact ⟨hx, hi⟩
    exact ⟨(hh t ⟨ht, h.2⟩).2.1, (hh t ⟨ht, h.2⟩).1⟩
  obtain ⟨hi₁, hy₁, he₁⟩ := hh 1 ⟨zero_lt_one, le_rfl⟩
  obtain ⟨A⟩ := hreg _ hy₁ he₁
  obtain ⟨y, hyY, hyE, hyi, hg, hg', hr, hj⟩ :=
    V.local_control A.toLocalPlot hi₁ (M.near_of_isOpen hE.isOpen_compl he₁)
  obtain ⟨hcl, hsub, heq⟩ := V.orbitSheet_of_arc hs (V.markedGroup_rational hyi) hreg hu hy
    (fun t ht => (hh t ht).2.2) hg
  rw [hu₀] at hcl hsub heq
  obtain ⟨γ, hγ⟩ := ProjectiveModel.exists_path_of_arc hu hy
  have hjoin : JoinedIn (M.value ⁻¹' ((Y : Set X) ∩ V.patch i)) (M.point (u 0)) (M.point (u 1)) :=
    ⟨γ, fun t => hγ ⟨t, rfl⟩⟩
  rw [hu₀] at hjoin
  exact ⟨y, hyY, hyE, hyi, hsub, heq.trans hr, hcl, V.groupPath_of_joinedIn (hjoin.trans hj) hsub, hg'⟩

end ZilberPink.Coordinates.Variation
