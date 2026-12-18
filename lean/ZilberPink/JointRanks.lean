import ZilberPink.DominatingLocalPlots
import ZilberPink.GenericImmersion
import ZilberPink.LocalPlotCover

/-!
# Simultaneous attainment of the three generic ranks

The group, domain and period ranks are attained together on
a Zariski dense set admitting immersed charts of full dimension.
This applies to a classically connected subvariety with local
parametrizations everywhere, or to an image with a smooth
connected dominating model.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Metric
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {Y : Subvariety X}
    (hc : IsPreconnected (M.value ⁻¹' (Y : Set X)))
    (hP : ∀ x ∈ (Y : Set X), ∃ d, Nonempty (M.LocalPlot (Y : Set X) x d))
    {i x : X} {B : Vec d → Mat r}

private theorem frequently_ranks_of_germ
    (hgerm : ∀ p, V.PeriodBoundGerm Y p x ↔ V.data.p Y ≤ p)
    (A : M.LocalPlot (Y : Set X) x d) (hi : x ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ A.g) B) (hm : V.dimPointLie x = V.data.g Y) :
    ∃ᶠ t in 𝓝 0, V.dimPointLie (A.g t) = V.data.g Y ∧
      (flagRank V.label (fun s => B (t + s)) : ℤ) = V.data.p Y := by
  obtain ⟨ε, he, _, ho, hd⟩ := V.exists_ball_rank_of_germ hgerm A hi hb
  let W := ball (0 : Vec d) ε
  let D := {t : W | (flagRank V.label (fun s => B (t.val + s)) : ℤ) = V.data.p Y}
  let E : Set (Vec d) := Subtype.val '' D
  have hE : IsOpen E := isOpen_ball.isOpenMap_subtype_val _ ho
  intro hn
  obtain ⟨δ, hδ, hu⟩ := Metric.mem_nhds_iff.mp
    (A.plot.eventually_plot.and (A.lands.and (hn.and (ball_mem_nhds _ he))))
  let U := ball (0 : Vec d) δ
  have hU : IsOpen U := isOpen_ball
  have h₀ : (0 : Vec d) ∈ U := mem_ball_self hδ
  letI : Nonempty U := ⟨⟨0, h₀⟩⟩
  obtain ⟨g, _, hg, hg'⟩ :=
    V.localRanks_of_connected hU (isConnected_ball hδ) (fun _ ht => (hu ht).1)
  have hmax : g = V.data.g Y := by
    obtain ⟨v, hv⟩ := hg'.nonempty
    exact le_antisymm (hv.symm.le.trans ((V.group_isGreatest Y).2 ⟨_, (hu v.property).2.1, rfl⟩))
      (by simpa only [A.center, hm] using (hg _ h₀).1)
  obtain ⟨u, huD, huU⟩ := hd.exists_mem_open (hU.preimage continuous_subtype_val)
    ⟨⟨0, mem_ball_self he⟩, h₀⟩
  have hnE : {t : U | t.val ∈ E}.Nonempty := ⟨⟨u, huU⟩, u, huD, rfl⟩
  obtain ⟨t, ht, v, hv, heq⟩ := hg'.exists_mem_open (hE.preimage continuous_subtype_val) hnE
  exact (hu t.property).2.2.1 ⟨ht.trans hmax, heq ▸ hv⟩

include hc hP in
/-- At a center of maximal group dimension the two maxima
occur simultaneously arbitrarily close to the origin. -/
theorem frequently_maximal_ranks (A : M.LocalPlot (Y : Set X) x d) (hi : x ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ A.g) B) (hm : V.dimPointLie x = V.data.g Y) :
    ∃ᶠ t in 𝓝 0, V.dimPointLie (A.g t) = V.data.g Y ∧
      (flagRank V.label (fun s => B (t + s)) : ℤ) = V.data.p Y :=
  V.frequently_ranks_of_germ
    (V.periodBoundGerm_iff_period_le hc hP (A.center ▸ A.lands.self_of_nhds)) A hi hb hm

/-- Simultaneous attainment in full-dimensional local coordinates.
The last condition is independent of the marking and frame. -/
def JointRanksAt (Y : Subvariety X) (x : X) : Prop :=
  V.dimPointLie x = V.data.g Y ∧ V.pointOrbitRank x = V.data.a Y ∧
    Nonempty (M.ImmersedPlot Y x (Order.height Y).toNat) ∧
    ∀ (d : ℕ) (P : M.LocalPlot (Y : Set X) x d) (i : X), x ∈ V.patch i →
      ∀ B : Vec d → Mat r, HorizontalFrame V.label (V.H i ∘ P.g) B →
        (flagRank V.label B : ℤ) = V.data.p Y

private theorem joint_ranks_of_germs (hc' : AnalyticCover M (Y : Set X))
    (hgerm : ∀ x ∈ (Y : Set X), ∀ p, V.PeriodBoundGerm Y p x ↔ V.data.p Y ≤ p)
    {D : Set X} (hD : IsClosed D) (hY : ¬ (Y : Set X) ⊆ D) :
    ∃ x ∈ (Y : Set X), x ∉ D ∧ V.JointRanksAt Y x := by
  obtain ⟨E, hE, hn, hI⟩ := M.generic_immersedPlot Y
  have hDE : ¬ (Y : Set X) ⊆ D ∪ E := fun h =>
    ((isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2) D E hD hE h).elim hY hn
  obtain ⟨x, hx, hne, hg, _⟩ := V.exists_max_avoiding Y hc' (hD.union hE) hDE
  obtain ⟨I⟩ := hI x hx fun h => hne (Or.inr h)
  let A := I.toLocalPlot
  have hxi : A.g 0 ∈ V.patch x := by rw [A.center]; exact V.covers x
  obtain ⟨B, hB⟩ := V.transversality x _ A.g A.plot
    (A.plot.eventually_of_near (V.openPatch _ _ hxi))
  have hv : ∀ᶠ t in 𝓝 0, A.g t ∉ D ∪ E :=
    A.plot.eventually_of_near (M.near_of_isOpen (hD.union hE).isOpen_compl (by rwa [A.center]))
  have hr := V.frequently_ranks_of_germ (hgerm x hx) A (V.covers x) hB hg
  obtain ⟨t, ⟨hgt, hpt⟩, hy, ht, hf, hl, hi, hS⟩ :=
    (hr.and_eventually (A.lands.and (hv.and (V.eventually_marked_local_plot A (V.covers x) hB)))).exists
  refine ⟨A.g t, hy, fun h => ht (Or.inl h), hgt,
    V.orbit_of_max_group (V.rankCover_of_analytic hc') hy hgt, hI _ hy fun h => ht (Or.inr h), ?_⟩
  intro k P i hm C hC
  refine le_antisymm (V.flagRank_le_period P.plot P.lands (P.center.symm ▸ hm) hC) ?_
  have hb := (V.periodBoundAt_iff_local_rank P hm hC).mpr le_rfl
  rw [← hpt]
  exact hb _ (fun s => A.g (t + s)) x (fun s => B (t + s)) (by simp) hf hl hi hS

include hc hP in
/-- Away from any proper closed condition there is a point
where the generic group, domain and period dimensions are
attained together. Every local parametrization and horizontal
frame there computes the period dimension. -/
theorem exists_joint_ranks_avoiding
    {D : Set X} (hD : IsClosed D) (hY : ¬ (Y : Set X) ⊆ D) :
    ∃ x ∈ (Y : Set X), x ∉ D ∧ V.JointRanksAt Y x :=
  V.joint_ranks_of_germs (analyticCover_of_localPlots hc hP)
    (fun _ hx => V.periodBoundGerm_iff_period_le hc hP hx) hD hY

/-- The subvariety itself may be singular. The existence of a
dominating model is a hypothesis. -/
theorem exists_joint_ranks_of_model (R : DominatingModel M (Y : Set X))
    {D : Set X} (hD : IsClosed D) (hY : ¬ (Y : Set X) ⊆ D) :
    ∃ x ∈ (Y : Set X), x ∉ D ∧ V.JointRanksAt Y x :=
  V.joint_ranks_of_germs R.analyticCover (fun _ hx => V.periodBoundGerm_iff_of_model R hx) hD hY

end ZilberPink.Coordinates.Variation
