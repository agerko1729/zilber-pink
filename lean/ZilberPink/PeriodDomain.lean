import ZilberPink.HorizontalArc
import ZilberPink.HorizontalRank
import ZilberPink.OrbitConstancy
import ZilberPink.Generic
import ZilberPink.RealArc

/-!
# Period dimension is bounded by domain dimension

Work on a ball in the parameter domain of a single witnessing plot.
A largest point group G exists there by analytic continuation and
Baire's theorem. Real-analytic arcs in G give complex Lie tangents.
Transversality identifies the flag derivative with half the induced
action of these tangents modulo the parabolic. The orbit rank of G
is constant on the ball and contributes to the domain test at a
point whose group is G. The center need not be such a point.
-/

namespace ZilberPink.Coordinates

open Set Filter Module
open scoped Topology

variable {k r : ℕ} {w : ℤ} {a : Fin r → ℤ} {H F : Vec k → Mat r}
  {Q : Matrix (Fin r) (Fin r) ℚ} {G : Set (Mat r)}

theorem rank_bound_of_independentMod (U P : Submodule ℂ (Mat r))
    (h : independentMod k (U : Set (Mat r)) (P : Set (Mat r))) :
    (k : ℤ) ≤ Filtered.rank P U := by
  obtain ⟨v, hv⟩ := (independentMod_iff_quotient U P k).mp h
  rw [Filtered.rank_eq_quotient]
  exact Int.ofNat_le.mpr (by simpa using hv.fintype_card_le_finrank)

/-- The group containing the tori is fixed throughout the germ. -/
theorem HorizontalFrame.independent_lie (hh : HorizontalFrame a H F)
    (hp : ∀ᶠ t in 𝓝 (0 : Vec k), Polarized w a Q (H t))
    (hG : RationalGroup G) (ht : ∀ᶠ t in 𝓝 (0 : Vec k), hodgeTorus w a (H t) ⊆ G)
    (hi : flagKernel a F ⊆ {0}) : independentMod k (lie G) (parabolic a (H 0)) := by
  have hb := hp.self_of_nhds.basis
  obtain ⟨E, h0, he, hker⟩ := hh.normalized hb
  rw [← h0]
  apply independentMod_of_flagKernel (h0.symm ▸ hb) (hker.symm ▸ hi)
  intro v
  refine ⟨_, ?_, he.horizontalArc_mod_parabolic hp h0 v⟩
  apply hG.real_deriv_mem_lie (horizontalArc_zero w a H v hb) _ (he.horizontalArc_analyticAt hp v)
  have hv : Tendsto (fun s : ℝ => (s : ℂ) • v) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.smul continuous_const :
      Continuous (fun s : ℝ => (s : ℂ) • v)).tendsto 0
  filter_upwards [hv.eventually (ht.and hp)] with t h
  exact hG.mul_mem _ (h.1 (torusOperator_mem w a _ h.2.basis Complex.I_ne_zero))
    _ (ht.self_of_nhds (torusOperator_mem w a _ hb (inv_ne_zero Complex.I_ne_zero)))

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (Z : Subvariety X)

/-- On any marked plot there is one rational group containing
the nearby Hodge tori. Its rank at the center is bounded by
the domain dimension of the variety containing the plot. -/
theorem exists_group_on_plot {i : X} {f : Vec k → X}
    (hf : M.Plot f) (hz : ∀ᶠ t in 𝓝 0, f t ∈ V.patch i ∧ f t ∈ (Z : Set X)) :
    ∃ (G : Set (Mat r)) (hG : RationalGroup G),
      (∀ᶠ t in 𝓝 0, hodgeTorus V.weight V.label (V.H i (f t)) ⊆ G) ∧
      Filtered.rank (parabolicSpace V.label (V.H i (f 0))) (lieSpace hG) ≤ V.data.a Z := by
  let H := V.H i ∘ f
  obtain ⟨ε, he, _, ht⟩ := V.exists_ball_torusOperator hf hz.self_of_nhds.1
  have he' : ∀ᶠ t in 𝓝 (0 : Vec k), t ∈ Metric.ball 0 ε := Metric.ball_mem_nhds _ he
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hz.and he')
  let U := Metric.ball (0 : Vec k) δ
  have h0 : (0 : Vec k) ∈ U := Metric.mem_ball_self hδ
  have hc : IsPreconnected U := (Metric.isConnected_ball hδ).isPreconnected
  have ha : AnalyticTorus V.weight V.label H U := fun z _ l j t hm => ht z l j t (hsub hm).2
  have hb : ∀ t ∈ U, (H t).det ≠ 0 := fun t hm => (V.polarized i (f t) (hsub hm).1.1).basis
  letI : Nonempty U := ⟨⟨0, h0⟩⟩
  obtain ⟨u, hu⟩ := (dense_largest_pointGroup Metric.isOpen_ball hc hb ha).nonempty
  let G := pointGroup V.weight V.label (H u)
  have hG : RationalGroup G := rational_pointGroup _ _ _ (hb u u.property)
  have hT : ∀ t ∈ U, hodgeTorus V.weight V.label (H t) ⊆ G :=
    fun t hm => (torus_le_pointGroup _ _ _).trans (hu t hm)
  have htg : ∀ᶠ t in 𝓝 (0 : Vec k), hodgeTorus V.weight V.label (H t) ⊆ G :=
    Filter.mem_of_superset (Metric.ball_mem_nhds _ hδ) (fun t hm => hT t hm)
  have ht' : ContinuousTorus V.weight V.label H U :=
    fun z hn l j => (ha z hn l j).continuousOn
  refine ⟨G, hG, htg, ?_⟩
  calc
    Filtered.rank (parabolicSpace V.label (H 0)) (lieSpace hG)
        = Filtered.rank (parabolicSpace V.label (H u)) (lieSpace hG) :=
      orbit_constant hc ht' hb hG hT h0 u.property
    _ = V.pointOrbitRank (f u) := (V.chart_orbitRank (hsub u.property).1.1).symm
    _ ≤ V.data.a Z := (V.domain_isGreatest Z).2 ⟨f u, (hsub u.property).1.2, rfl⟩

theorem periodTest_le_domain (hk : V.periodTest (Z : Set X) k) : (k : ℤ) ≤ V.data.a Z := by
  obtain ⟨i, f, F, hf, hz, hF, hker⟩ := hk
  let H := V.H i ∘ f
  have hp : ∀ᶠ t in 𝓝 (0 : Vec k), Polarized V.weight V.label (V.Q i) (H t) :=
    hz.mono fun t ht => V.polarized _ _ ht.1
  obtain ⟨G, hG, htg, hr⟩ := V.exists_group_on_plot Z hf hz
  have hi := hF.independent_lie hp hG htg hker
  exact (rank_bound_of_independentMod _ _ hi).trans hr

/-- Unconditional, including on singular subvarieties. -/
theorem period_le_domain : V.data.p Z ≤ V.data.a Z := by
  classical
  apply V.periodTest_le_domain Z
  exact Nat.findGreatest_spec (Nat.zero_le _) (V.periodTest_zero Z.isIrreducible.1)

theorem defect_nonneg : 0 ≤ V.data.δ Z := sub_nonneg.mpr (V.period_le_domain Z)

end Variation
end ZilberPink.Coordinates
