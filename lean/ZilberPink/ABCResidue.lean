import ZilberPink.AAZProjection
import ZilberPink.AAWEstimate
import ZilberPink.AAYOmega

/-!
# Arithmetic cost and sampling on the displaced base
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

theorem projected_samples (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hc : ∀ i, Negligible I u g (fun a => D.graph (y a) i - z a i)) (hg : Gap I u g z)
    (N : Locus.MaximalSystem I u z)
    (B : ProjectiveModel.BaseLocus (M := M) I u L.j (M.pointsOf (b ∘ z)) (b ∘ z)) :
    Tendsto (M.point ∘ (b ∘ z)) (I : Filter ℕ) (𝓝 (M.point x)) ∧
    M.BaseSamples I u g L.j B.Y (b ∘ z) ∧ Subpower I (M.chartCost ∘ B.Y) u ∧
    (∀ᶠ a in (I : Filter ℕ), Chow.DefinedOverAlgebraics M.chow (B.Y a : Set X)) ∧
    ∀ᶠ a in (I : Filter ℕ), Nonempty (M.ImmersedPlot (B.Y a) (b (z a)) (Locus.dimension B.N.s)) := by
  let i : Fin n ↪ Fin ν := Fin.castAddEmb (r*r)
  have hr := D.residue_represents hM hu hy hc hg N
  have ht : Tendsto z (I : Filter ℕ) (𝓝 (D.graph x)) := tendsto_of_negligible_coords hu
    (D.germAnalytic_graph.continuousAt.tendsto.comp hy) hc
  have hv := (D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto).comp ht
  have hp : Tendsto (M.point ∘ L.g) (𝓝 0) (𝓝 (M.point x)) := by
    simpa only [Function.comp_apply,L.center] using L.plot.continuousAt_point.tendsto
  have hx : ∀ᶠ a in (I : Filter ℕ), M.rep ((b ∘ z) a) L.j ≠ 0 ∧ M.chart L.j ((b ∘ z) a) = z a ∘ i :=
    (hv.eventually L.chart).and (hr.mono fun a h => h.self_of_nhds (N.chart a).center_mem)
  have hm := ProjectiveModel.baseSamples_of_gap i hg hx
  have hh := B.small hm hu.2 hM
  refine ⟨hp.comp hv,⟨?_,?_⟩,hh.1,hh.2,B.immersedPlot hm hu.2 hM⟩
  · filter_upwards [hm.mem,B.contains] with a ha hc
    exact ⟨hc ha.1,ha.2⟩
  intro q hq hlow
  exact B.vanishes hm hu.2 hq (hm.gap q hq hlow)

omit D in
theorem subpower_intrinsicHeight_of_chartCost {Y : ℕ → Subvariety X}
    (hu : Tendsto u (I : Filter ℕ) atTop) (h : V.HasIntrinsicEstimate Set.univ)
    (hd : ∀ᶠ a in (I : Filter ℕ), Chow.DefinedOverAlgebraics M.chow (Y a : Set X))
    (hc : Subpower I (M.chartCost ∘ Y) u) : Subpower I (V.intrinsicHeight ∘ Y) u := by
  obtain ⟨N,hN⟩ := (V.hasIntrinsicEstimate_iff_polynomial _).mp h
  intro k
  filter_upwards [hd,((subpower_const hu 2).add hu hc).pow N k] with a hd hb
  exact (Nat.pow_le_pow_left (hN _ (Set.subset_univ _) hd) k).trans hb

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
