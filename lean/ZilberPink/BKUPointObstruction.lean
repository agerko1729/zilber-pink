import ZilberPink.BKUDescentComponents
import ZilberPink.SPLoci

/-!
# An obstruction in a single arithmetic patch

At an optimal singleton, constant samples already test descent.
There is no requirement on jet comparisons away from the center.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Set Filter Precision Separation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {B : ModelObj} {r d : ℕ} {V : Variation B.M r} {x : B.X}
    {L : B.M.ImmersedPlot (whole B.X) x d} {D : V.ArithmeticPatch L}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {A : Set B.X}

private theorem has_point_plot (B : ModelObj) (x : B.X) :
    Nonempty (B.M.ImmersedPlot (ZilberPink.point x) x 0) := by
  obtain ⟨E,_,hne,ht⟩ := B.M.generic_immersedPlot (ZilberPink.point x)
  obtain ⟨y,hy,he⟩ := Set.not_subset.mp hne
  change y = x at hy
  subst y
  have hd : (Order.height (ZilberPink.point x)).toNat = 0 := Int.natCast_inj.mp (B.point_dim x)
  rw [hd] at ht
  exact ht x (mem_singleton _) he

/-- No lower bound on the precision beyond nonnegativity is needed. -/
theorem HasRankJetTest.point_defined
    (h : D.HasRankJetTest I u g (fun _ => x) (fun _ => ZilberPink.point x))
    (hB : B.M.StableOverAlgebraics) (ha : Chow.DefinedOverAlgebraics B.M.chow A)
    (hf : (optima V.data.e (B.M.arithmeticInside A)).Finite)
    (hx : ZilberPink.point x ∈ optima V.data.e (inside A))
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) : Chow.DefinedOverAlgebraics B.M.chow {x} := by
  let Z := ZilberPink.point x
  let y := fun _ : ℕ => x
  have hy : Tendsto (B.M.point ∘ y) (I : Filter ℕ) (𝓝 (B.M.point x)) := tendsto_const_nhds
  have hd : (Order.height Z).toNat = 0 := Int.natCast_inj.mp (B.point_dim x)
  obtain ⟨T⟩ := has_point_plot B x
  have hxi : B.M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  obtain ⟨s,W,hW⟩ := T.exists_graphBasis hxi D.germAnalytic_graph (B.M.near_of_forall x D.graph_projection)
  have hm : Samples (I : Filter ℕ) u g (D.graph ∘ y) (fun _ => W) :=
    ⟨fun i => Sampling.moderate_of_limit hu (tendsto_const_nhds (x:=D.graph x i)),
      fun _ j => j.elim0,fun _ _ _ j => j.elim0⟩
  obtain ⟨z,P,he⟩ := h.defect_le B.smooth hB hu hy (.of_forall fun _ => hd) hm
    (.of_forall fun _ => ⟨T,hW⟩) (fun C => hu.2.eventually (eventually_ge_atTop (C*V.intrinsicHeight Z)))
  have hA := P.component_inside hB hu hy ha (.of_forall fun _ => hx.1 (mem_singleton x))
  have hp := D.residue_baseSamples hB hu hy P.close P.gap P.N
  have hc := (P.B.small hp hu.2 hB).2
  have ht := P.basePoint_limit hu hy
  have hl : B.M.point x ∈ closure {t | ∃ Y ∈ B.M.arithmeticInside A,
      B.M.value t ∈ (Y : Set B.X) ∧ V.data.e Y ≤ V.data.e Z} := by
    apply isClosed_closure.mem_of_tendsto ht
    filter_upwards [hA,hc,P.B.contains,hp.mem,he] with a hA hc hi hm he
    exact subset_closure ⟨P.B.Y a,⟨hA,hc⟩,hi hm.1,he⟩
  obtain ⟨Y,hY,hle,he⟩ := V.arithmetic_dominates_of_limits (Z:=Z) hf (fun v hv => by
    change v = x at hv
    rwa [hv])
  rcases hle.eq_or_lt with rfl | hlt
  · exact hY.1.2
  exact (he.not_gt (hx.2 _ hY.1.1 hlt)).elim

theorem not_rankJetTest_of_optimal_point (D : V.ArithmeticPatch L)
    (hB : B.M.StableOverAlgebraics) (ha : Chow.DefinedOverAlgebraics B.M.chow A)
    (hf : (optima V.data.e (B.M.arithmeticInside A)).Finite)
    (hx : ZilberPink.point x ∈ optima V.data.e (inside A))
    (hn : ¬ Chow.DefinedOverAlgebraics B.M.chow {x}) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) :
    ¬ D.HasRankJetTest I u g (fun _ => x) (fun _ => ZilberPink.point x) :=
  fun h => hn (h.point_defined hB ha hf hx hu)

/-- The rank test at an arithmetic singleton is inactive for a
representative. On optimal singletons this is also necessary. -/
theorem rankJetTest_iff_defined_point (D : V.ArithmeticPatch L)
    (hB : B.M.StableOverAlgebraics) (ha : Chow.DefinedOverAlgebraics B.M.chow A)
    (hf : (optima V.data.e (B.M.arithmeticInside A)).Finite)
    (hx : ZilberPink.point x ∈ optima V.data.e (inside A))
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) :
    D.HasRankJetTest I u g (fun _ => x) (fun _ => ZilberPink.point x) ↔
      Chow.DefinedOverAlgebraics B.M.chow {x} := by
  refine ⟨fun h => h.point_defined hB ha hf hx hu,fun hd => ?_⟩
  have hy : Tendsto (B.M.point ∘ (fun _ : ℕ => x)) (I : Filter ℕ) (𝓝 (B.M.point x)) := tendsto_const_nhds
  obtain ⟨z,⟨P⟩⟩ := D.exists_representative hB hu hy
  refine ⟨z,P,?_⟩
  filter_upwards [P.component_inside hB hu hy hd (.of_forall fun _ => mem_singleton x)] with a h hr
  exact (hr.not_ge (V.domain_mono (show P.B.Y a ≤ ZilberPink.point x from h))).elim

/-- For every choice of representative, on a set in the ultrafilter
the rank test is active and every degree and order fail simultaneously. -/
theorem Representative.obstruction_of_optimal_point {z : ℕ → Vec (B.n+r*r)}
    (P : D.Representative I u g (fun _ => x) z)
    (hB : B.M.StableOverAlgebraics) (ha : Chow.DefinedOverAlgebraics B.M.chow A)
    (hf : (optima V.data.e (B.M.arithmeticInside A)).Finite)
    (hx : ZilberPink.point x ∈ optima V.data.e (inside A))
    (hn : ¬ Chow.DefinedOverAlgebraics B.M.chow {x}) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) :
    ∀ᶠ a in (I : Filter ℕ), V.pointOrbitRank x < V.data.a (P.B.Y a) ∧ 0 < V.data.g (P.B.Y a) ∧
      ∀ l s : ℕ, 0 < s → s * Module.finrank ℂ (Jets.groupPolynomials (P.jetGroup a) l) ≤
        Jets.weight (Jets.pullback (P.jetGroup a) l (P.jetMap a)) s + s ^ V.data.g (P.B.Y a) := by
  have he := D.not_rankJetTest_of_optimal_point hB ha hf hx hn hu
  unfold HasRankJetTest at he
  have h := Ultrafilter.eventually_not.mpr (not_exists.mp (not_exists.mp he z) P)
  filter_upwards [h] with a h
  push Not at h
  obtain ⟨hr,hd,hw⟩ := h
  exact ⟨((V.domain_isGreatest (ZilberPink.point x)).2 ⟨x,mem_singleton x,rfl⟩).trans_lt hr,
    Nat.pos_of_ne_zero hd,hw⟩

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
