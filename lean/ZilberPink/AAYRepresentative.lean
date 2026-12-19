import ZilberPink.AAYMarking
import ZilberPink.AASRepresentative
import ZilberPink.AAZTorsor

/-!
# Gap representatives above a smooth arithmetic patch

These representatives are tuples in affine space. The prime
and the base component use the same lifted tuple. Membership
in the comparison graph is a separate condition.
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

open scoped Matrix.Norms.Frobenius

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

structure Representative (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (y : ℕ → X) (z : ℕ → Vec ν) where
  close : ∀ i, Negligible I u g (fun a => D.graph (y a) i - z a i)
  gap : Gap I u g z
  N : Locus.MaximalSystem I u z
  B : ProjectiveModel.BaseLocus (M := M) I u L.j (M.pointsOf (b ∘ z)) (b ∘ z)

theorem residue_baseSamples (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hc : ∀ i, Negligible I u g (fun a => D.graph (y a) i - z a i)) (hg : Gap I u g z)
    (N : Locus.MaximalSystem I u z) : M.BaseSamples I u g L.j (M.pointsOf (b ∘ z)) (b ∘ z) := by
  have hz := tendsto_of_negligible_coords hu (D.germAnalytic_graph.continuousAt.tendsto.comp hy) hc
  have hp := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto.comp hz
  apply ProjectiveModel.baseSamples_of_gap (Fin.castAddEmb (r*r)) hg
  filter_upwards [hp.eventually L.chart,D.residue_represents hM hu hy hc hg N] with a hj ha
  exact ⟨hj,ha.self_of_nhds (N.chart a).center_mem⟩

theorem representative_of_gap (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hc : ∀ i, Negligible I u g (fun a => D.graph (y a) i - z a i)) (hg : Gap I u g z) :
    Nonempty (D.Representative I u g y z) := by
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu.2 z
  obtain ⟨B⟩ := (D.residue_baseSamples hM hu hy hc hg N).exists_locus hu.2
  exact ⟨⟨hc,hg,N,B⟩⟩

theorem exists_representative (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) : ∃ z, Nonempty (D.Representative I u g y z) := by
  have hz : Tendsto (D.graph ∘ y) (I : Filter ℕ) (𝓝 (D.graph x)) := D.germAnalytic_graph.continuousAt.tendsto.comp hy
  obtain ⟨z,hc,hg⟩ := exists_gap_representative hu (fun i => Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp hz i))
  exact ⟨z,D.representative_of_gap hM hu hy hc hg⟩

namespace Representative

variable {D} (P : D.Representative I u g y z)

def RankBound : Prop := ∀ᶠ a in (I : Filter ℕ), V.data.g (P.B.Y a) ≤
  Module.finrank ℂ ((PrimeChart.zariskiTangent (P.N.prime a) (z a)).map (derivativeAt D.marking (z a)))

def Contained : Prop := ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (z a), w ∈ PrimeChart.locus (P.N.prime a) →
  D.marking w ∈ V.germGroup (P.B.Y a) D.i (b (z a))

include P in
theorem limit (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) : Tendsto z (I : Filter ℕ) (𝓝 (D.graph x)) :=
  tendsto_of_negligible_coords hu (D.germAnalytic_graph.continuousAt.tendsto.comp hy) P.close

include P in
theorem chart (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) :
    ∀ᶠ a in (I : Filter ℕ), M.chart L.j (b (z a)) = π (z a) :=
  (D.residue_represents hM hu hy P.close P.gap P.N).mono fun a h => h.self_of_nhds (P.N.chart a).center_mem

theorem contained_of_lowTorsor (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) (ht : D.LowTorsor I u z P.B.Y) : P.Contained :=
  D.containment_of_lowTorsor hM hu hy P.close P.gap P.N P.B ht

end Representative

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
