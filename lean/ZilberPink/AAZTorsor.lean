import ZilberPink.AAZProjection
import ZilberPink.ListVanishing

/-!
# From low equations on the frame torsor to containment

This is the local containment step in OpenAI, *Effective
Zilber–Pink for mixed Shimura varieties*, §7. The base of
the original point need not lie in the component. Evaluate
the equations first at the true frame above the corrected
base, then at the displaced frame.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r
local notation "π" => FrameTuple.base n r
local notation "b" => L.g ∘ L.q ∘ π

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

/-- Local equations over the projected base. It suffices that
they vanish on actual frames and that their zeros lie in
the torsor. There is no condition on the prime upstairs. -/
def LowTorsor (I : Ultrafilter ℕ) (u : ℕ → ℕ) (z : ℕ → Vec ν) (Y : ℕ → Subvariety X) : Prop :=
  ∃ E : ℕ → Finset (JetRing ν), LowHeightList I u E ∧
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (z a), RepresentsBase (L := L) w → b w ∈ (Y a : Set X) →
      (∀ p ∈ E a, eval (D.lift (π w)) p = 0) ∧
      ((∀ p ∈ E a, eval w p = 0) → D.marking w ∈ V.germGroup (Y a) D.i (b (z a)))

theorem containment_of_lowTorsor (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hc : ∀ i, Negligible I u g (fun a => D.graph (y a) i - z a i)) (hg : Gap I u g z)
    (N : Locus.MaximalSystem I u z)
    (B : ProjectiveModel.BaseLocus (M := M) I u L.j (M.pointsOf (b ∘ z)) (b ∘ z))
    (ht : D.LowTorsor I u z B.Y) :
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (z a), w ∈ PrimeChart.locus (N.prime a) →
      D.marking w ∈ V.germGroup (B.Y a) D.i (b (z a)) := by
  obtain ⟨E,hE,h⟩ := ht
  have hpr := D.projection_into_component hM hu hy hc hg N B
  let f := D.lift ∘ π
  have he (t) : f (D.graph t) = D.graph t := congrArg D.lift (FrameTuple.base_pack _ _)
  have hf : AnalyticAt ℂ f (D.graph x) := by
    have ha : AnalyticAt ℂ D.lift (M.chart L.j x) := FrameTuple.analytic_pack analyticAt_id
      (fun i j => (D.analytic i j).comp_of_eq L.analytic L.origin)
    exact ha.comp_of_eq (FrameTuple.analytic_base n r _) (FrameTuple.base_pack _ _)
  have hv : Tendsto (D.graph ∘ y) (I : Filter ℕ) (𝓝 (D.graph x)) :=
    D.germAnalytic_graph.continuousAt.tendsto.comp hy
  have hm (i) : Moderate I u g (fun a => f (z a) i) := Sampling.moderate_of_limit hu
    (tendsto_pi_nhds.mp (hf.continuousAt.tendsto.comp (tendsto_of_negligible_coords hu hv hc)) i)
  have hd (i) : Negligible I u g (fun a => f (z a) i - z a i) := by
    have hs := negligible_analytic_coords hu hv hc hf i
    simpa only [Function.comp_apply,he,sub_sub_sub_cancel_left] using (hc i).sub hu hs
  have hzero : ∀ᶠ a in (I : Filter ℕ), ∀ p ∈ E a, eval (f (z a)) p = 0 := by
    filter_upwards [h,hpr] with a ha hp
    obtain ⟨hr,hb⟩ := hp.self_of_nhds (N.chart a).center_mem
    exact (ha.self_of_nhds hr hb).1
  have hz := hE.eventually_vanish hu hm hd hg hzero
  have hmem : ∀ᶠ a in (I : Filter ℕ), ∀ p ∈ E a, p ∈ (N.prime a).asIdeal := by
    apply hE.eventually_all
    intro q hq hq'
    apply (N.low_iff hu.2 hq).mpr
    filter_upwards [hz] with a ha
    rcases hq' a with h₁ | h₁
    · exact ha _ h₁
    · rw [h₁,map_zero]
  filter_upwards [hpr,h,hmem] with a hp ha hm
  filter_upwards [hp,ha] with w hp ha hw
  exact (ha (hp hw).1 (hp hw).2).2 (fun p hq => hw _ (hm p hq))

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
