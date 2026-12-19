import ZilberPink.AARRational
import ZilberPink.AARClose
import ZilberPink.ZOResidue
import ZilberPink.ZLAmbient

/-!
# Projection of a residue prime into the base patch

The representative may be off the comparison graph. The
algebraic chart equations still hold throughout its prime.
Near the limit they suffice for the parametrization to
recover the base coordinates.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

theorem residue_represents (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hc : ∀ i, Negligible I u g (fun a => D.graph (y a) i - z a i)) (hg : Gap I u g z)
    (N : Locus.MaximalSystem I u z) :
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (z a), w ∈ PrimeChart.locus (N.prime a) → RepresentsBase (L := L) w := by
  let j : Fin n ↪ Fin ν := Fin.castAddEmb (r*r)
  have hp (t : X) : D.graph t ∘ j = M.chart L.j t := FrameTuple.base_pack _ _
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have hy' := D.germAnalytic_graph.continuousAt.tendsto.comp hy
  have hm (i) : Moderate I u g (fun a => D.graph (y a) i) := Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp hy' i)
  have hz : Tendsto z (I : Filter ℕ) (𝓝 (D.graph x)) := tendsto_of_negligible_coords hu hy' hc
  obtain ⟨E,hE,hspan⟩ := hM.exists_chart_equations L.j
  have he (p) (h : p ∈ E) : ∀ᶠ a in (I : Filter ℕ), rename j p ∈ (N.prime a).asIdeal := by
    have hlow := (lowHeight_const hu.2 (hE p h)).rename j
    apply (N.negligible_iff hu.2 hg hlow).mp
    apply (hlow.eval hu hm hc).2.neg.congr
    filter_upwards [L.recovers.eventually_of_tendsto hy] with a ha
    have hi := (M.mem_chartIdeal _ _ _).mp (hspan ▸ Ideal.subset_span h)
    have hv : eval (D.graph (y a)) (rename j p) = 0 := by
      rw [eval_rename,hp]
      exact hi _ (Set.mem_univ _) (ha (Set.mem_univ _)).1
    simp only [hv,zero_sub,neg_neg]
  have ht : Tendsto (FrameTuple.base n r) (𝓝 (D.graph x)) (𝓝 (M.chart L.j x)) :=
    hp x ▸ (FrameTuple.analytic_base n r (D.graph x)).continuousAt.tendsto
  obtain ⟨U,hU,hr⟩ := L.recovers.in_chart hj
  have hb := M.eventually_affinePiece L.j (whole X) ⟨x,Set.mem_univ _,hj⟩ hj
  have hloc := ht.eventually (hb.and hU)
  filter_upwards [(eventually_all_finset E).mpr he,hz.eventually hloc.eventually_nhds] with a he ha
  filter_upwards [ha] with w hw hv
  have hl : M.chartIdeal L.j Set.univ ≤ RingHom.ker (eval (FrameTuple.base n r w)) := by
    rw [← hspan,Ideal.span_le]
    intro q hq
    exact (eval_rename j w q).symm.trans (hv _ (he q hq))
  obtain ⟨b,_,hj,he⟩ := hw.1 hl
  unfold RepresentsBase
  rw [← he,(hr b hj (he.symm ▸ hw.2) (Set.mem_univ _)).2]


end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
