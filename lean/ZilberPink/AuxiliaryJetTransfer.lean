import ZilberPink.AuxiliaryJetGroup
import ZilberPink.ABIAuxiliary

/-!
# Jet comparison without containment of the discrepancy

The rational differential equation and one auxiliary
solution in the group suffice to put the normalized
solution at the representative in the same group.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


namespace Representative

variable {D} (P : D.Representative I u g y z)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))


open Module

include hM hu hy in
theorem validRows_of_residue : ∃ R, P.ValidRows R := by
  obtain ⟨R,hR⟩ := Jets.exists_rows D
  refine ⟨R,?_⟩
  filter_upwards [(P.limit hu hy).eventually hR,D.residue_represents hM hu hy P.close P.gap P.N,
    P.N.system.zero] with a hR hr hz
  let C := P.N.chart a
  have ht : Tendsto C.c (𝓝 0) (𝓝 (z a)) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  exact hR _ _ C.center C.analytic (((ht.eventually hr).and (C.eventually_locus hz)).mono fun _ h => h.1 h.2)

variable (hs : M.Smooth) {R : Jets.Rows n r} (hR : P.ValidRows R)
local notation "β" => Jets.Probe P.N.s P.N.p R

include hM hu hy hs hR in
theorem twist_of_auxiliary :
    ∀ᶠ a in (I : Filter ℕ), ∀ b : β, P.Auxiliary a b → ∀ᶠ t in 𝓝 0, Jets.twist (P.jetMap a) t ∈ P.jetGroup a := by
  filter_upwards [P.N.system.zero,P.jetGroup_dimension hs hM hu hy,hR] with a hz hG hR b hb
  obtain ⟨hG,_⟩ := hG
  let c : β := ⟨a,z a,P.N.chart a,P.jetMap a,hR⟩
  have hr (i) (hi : i ∈ P.N.s) : P.N.p b.index i ∈ (P.N.prime a).asIdeal := by
    rw [hb.1]
    exact (P.N.chart a).row_mem hz hi
  have hle : b.chart.prime ≤ c.chart.prime :=
    b.chart.prime_le (fun i hi => hb.2.1 _ (hr i hi)) hb.2.1 hr
  exact Jets.Probe.twist_mem_of_probe hG c b hb.1 hle hb.2.2 hu.2 P.N.system.low

include hM hu hy hs hR in
theorem finrank_le_auxiliary (l j : ℕ) :
    ∀ᶠ a in (I : Filter ℕ), ∀ b : β, P.Auxiliary a b →
      finrank ℂ (Jets.vanishing (Jets.pullback (P.jetGroup a) l (P.jetMap a)) j) ≤
        finrank ℂ (Jets.vanishing (Jets.pullback (P.jetGroup a) l b.φ) j) := by
  have hr := JetFamily.rank_on_prime P.N hu.2
    (Jets.Probe.low_matrix (s := P.N.s) (R := R) hu.2 P.N.system.low l j)
  filter_upwards [hr,hR,P.twist_of_auxiliary hM hu hy hs hR] with a hr hR ht b hb
  let c : β := ⟨a,z a,P.N.chart a,P.jetMap a,hR⟩
  have h₁ := c.matrix_rank_of_twist (ht b hb) l j
  have h₂ := b.matrix_rank_of_twist hb.2.2 l j
  have h₃ : (b.matrix l j).rank ≤ (c.matrix l j).rank := hr c b rfl hb.1 rfl hb.2.1
  change finrank ℂ (Jets.vanishing (Jets.pullback (P.jetGroup a) l c.φ) j) ≤ _
  omega

include hM hu hy hs hR in
theorem weight_le_auxiliary (l k : ℕ) :
    ∀ᶠ a in (I : Filter ℕ), ∀ b : β, P.Auxiliary a b →
      Jets.weight (Jets.pullback (P.jetGroup a) l (P.jetMap a)) k ≤ Jets.weight (Jets.pullback (P.jetGroup a) l b.φ) k := by
  filter_upwards [(eventually_all_finset (Finset.range k)).mpr (fun j _ => P.finrank_le_auxiliary hM hu hy hs hR l (j+1))]
    with a h b hb
  exact Finset.sum_le_sum fun j hj => h j hj b hb

include hM hu hy hs hR in
theorem jetBounds_of_auxiliary (h : P.HasAuxiliaryBounds R) : D.HasJetBounds I u g y := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun l k hl hk => ⟨z,P,?_⟩⟩
  filter_upwards [P.weight_le_auxiliary hM hu hy hs hR l k,hC l k hl hk] with a h hC
  obtain ⟨b,hb,hC⟩ := hC
  exact (Nat.cast_le.mpr (h b hb)).trans hC

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
