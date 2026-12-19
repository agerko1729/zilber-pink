import ZilberPink.ABIWeight
import ZilberPink.ABIMaximal

/-!
# Transferring upper jet bounds from auxiliary centers

At the residue representative the rank is maximal and the
weight minimal. On the same affine locus one can therefore
test at any center of a chart for the same implicit equations.
Only the normalized discrepancy must belong to the group.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative

open Filter Precision Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} {D : V.ArithmeticPatch L}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}
    (P : D.Representative I u g y z) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) (hc : P.Contained)

def ValidRows (R : Jets.Rows n r) : Prop := ∀ᶠ a in (I : Filter ℕ), R.On (P.N.chart a).c (P.jetMap a)

def Auxiliary {R : Jets.Rows n r} (a : ℕ) (b : Jets.Probe P.N.s P.N.p R) : Prop :=
  b.index = a ∧ b.center ∈ PrimeChart.locus (P.N.prime a) ∧ ∀ᶠ t in 𝓝 0, Jets.twist b.φ t ∈ P.jetGroup a

include hM hu hy hc in
theorem exists_validRows : ∃ R, P.ValidRows R := by
  obtain ⟨R,hR⟩ := Jets.exists_rows D
  refine ⟨R,?_⟩
  filter_upwards [P.valid_charts hM hu hy hc R hR,P.N.system.zero] with a h hz
  exact (h _ _ (P.N.chart a) hz rfl).1

include hs hM hu hy hc in
theorem finrank_jet_min {R : Jets.Rows n r} (hR : P.ValidRows R) (l j : ℕ) :
    ∀ᶠ a in (I : Filter ℕ), ∀ b : Jets.Probe P.N.s P.N.p R, P.Auxiliary a b →
      finrank ℂ (Jets.vanishing (Jets.pullback (P.jetGroup a) l (P.jetMap a)) j) ≤
        finrank ℂ (Jets.vanishing (Jets.pullback (P.jetGroup a) l b.φ) j) := by
  have hr := JetFamily.rank_on_prime P.N hu.2
    (Jets.Probe.low_matrix (s := P.N.s) (R := R) hu.2 P.N.system.low l j)
  filter_upwards [hr,hR,P.jetMap_mem hc,P.jetGroup_dimension hs hM hu hy] with a hr hR hm hG b hb
  obtain ⟨hG,_⟩ := hG
  let c : Jets.Probe P.N.s P.N.p R := ⟨a,z a,P.N.chart a,P.jetMap a,hR⟩
  have ht : ∀ᶠ t in 𝓝 0, Jets.twist c.φ t ∈ P.jetGroup a :=
    hm.mono fun _ h => hG.mul_mem _ (hG.inv_mem h) _ hm.self_of_nhds
  have h₁ := c.matrix_rank_of_twist ht l j
  have h₂ := b.matrix_rank_of_twist hb.2.2 l j
  have h₃ : (b.matrix l j).rank ≤ (c.matrix l j).rank := hr c b rfl hb.1 rfl hb.2.1
  change finrank ℂ (Jets.vanishing (Jets.pullback (P.jetGroup a) l c.φ) j) ≤ _
  omega

include hs hM hu hy hc in
theorem jet_weight_min {R : Jets.Rows n r} (hR : P.ValidRows R) (l k : ℕ) :
    ∀ᶠ a in (I : Filter ℕ), ∀ b : Jets.Probe P.N.s P.N.p R, P.Auxiliary a b →
      Jets.weight (Jets.pullback (P.jetGroup a) l (P.jetMap a)) k ≤ Jets.weight (Jets.pullback (P.jetGroup a) l b.φ) k := by
  filter_upwards [(eventually_all_finset (Finset.range k)).mpr (fun j _ => P.finrank_jet_min hs hM hu hy hc hR l (j+1))]
    with a h b hb
  exact Finset.sum_le_sum fun j hj => h j hj b hb

def HasAuxiliaryBounds (R : Jets.Rows n r) : Prop :=
  ∃ C : ℝ, ∀ l k : ℕ, 0 < l → 0 < k → ∀ᶠ a in (I : Filter ℕ), ∃ b : Jets.Probe P.N.s P.N.p R,
    P.Auxiliary a b ∧ Jets.LinearBound C l k (P.jetGroup a) b.φ

include hs hM hu hy hc in
theorem hasJetBounds_iff_auxiliary {R : Jets.Rows n r} (hR : P.ValidRows R) :
    D.HasJetBounds I u g y ↔ P.HasAuxiliaryBounds R := by
  rw [P.hasJetBounds_iff hs hM hu hy hc]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,fun l k hl hk => ?_⟩
    filter_upwards [hC l k hl hk,hR,P.jetMap_mem hc,P.jetGroup_dimension hs hM hu hy] with a h hR hm hG
    obtain ⟨hG,_⟩ := hG
    let b : Jets.Probe P.N.s P.N.p R := ⟨a,z a,P.N.chart a,P.jetMap a,hR⟩
    exact ⟨b,⟨rfl,(P.N.chart a).center_mem,hm.mono fun _ h => hG.mul_mem _ (hG.inv_mem h) _ hm.self_of_nhds⟩,h⟩
  rintro ⟨C,hC⟩
  refine ⟨C,fun l k hl hk => ?_⟩
  filter_upwards [P.jet_weight_min hs hM hu hy hc hR l k,hC l k hl hk] with a h hC
  obtain ⟨b,hb,hC⟩ := hC
  exact (Nat.cast_le.mpr (h b hb)).trans hC

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative
