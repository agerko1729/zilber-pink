import ZilberPink.AAYBase
import ZilberPink.AAQBoundary
import ZilberPink.AAEGraph
import ZilberPink.ZOLifts

/-!
# The germ of the projected low locus

A representative need not lie on the comparison graph.
The whole prime germ above it projects into the actual
arithmetic component of its base.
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

theorem projection_into_component (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hc : ∀ i, Negligible I u g (fun a => D.graph (y a) i - z a i)) (hg : Gap I u g z)
    (N : Locus.MaximalSystem I u z)
    (B : ProjectiveModel.BaseLocus (M := M) I u L.j (M.pointsOf (b ∘ z)) (b ∘ z)) :
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (z a), w ∈ PrimeChart.locus (N.prime a) →
      RepresentsBase (L := L) w ∧ b w ∈ (B.Y a : Set X) := by
  let i : Fin n ↪ Fin ν := Fin.castAddEmb (r*r)
  have hr := D.residue_represents hM hu hy hc hg N
  have ht : Tendsto z (I : Filter ℕ) (𝓝 (D.graph x)) := tendsto_of_negligible_coords hu
    (D.germAnalytic_graph.continuousAt.tendsto.comp hy) hc
  have he : (L.q ∘ π) (D.graph x) = 0 := by
    simp only [Function.comp_apply,graph,lift,FrameTuple.base_pack,L.origin]
  have hh : AnalyticAt ℂ (L.q ∘ π) (D.graph x) :=
    L.analytic.comp_of_eq (FrameTuple.analytic_base n r _) (FrameTuple.base_pack _ _)
  have hj : ∀ᶠ w in 𝓝 (D.graph x), M.rep (b w) L.j ≠ 0 :=
    (he ▸ hh.continuousAt.tendsto).eventually L.chart
  have hx : ∀ᶠ a in (I : Filter ℕ), M.rep ((b ∘ z) a) L.j ≠ 0 ∧ M.chart L.j ((b ∘ z) a) = z a ∘ i :=
    (ht.eventually hj).and (hr.mono fun a h => h.self_of_nhds (N.chart a).center_mem)
  have hm := ProjectiveModel.baseSamples_of_gap i hg hx
  have hp := B.N.exact_projection_mem N i hu.2 (hx.mono fun _ h => h.2)
  filter_upwards [hr,ht.eventually hj.eventually_nhds,B.prime_ideal_eq_of_mem hm.mem hu.2 hM,hp]
    with a hr hj he hp
  filter_upwards [hr,hj] with w hr hj hw
  refine ⟨hr hw,ProjectiveModel.mem_of_chartIdeal hj (fun p h => ?_)⟩
  rw [← he] at h
  rw [show M.chart L.j (b w) = w ∘ i from hr hw]
  exact (eval_rename i w p).symm.trans (hw _ (hp p h))

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
