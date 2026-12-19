import ZilberPink.CurveJetSingleton
import ZilberPink.ABHGrowth

/-!
# Low complexity of convergent numerical samples

Only heights on the numerical locus matter here. The arithmetic
separation exponent depends on the model alone.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hd : sdim (whole X) ≤ 1)

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {y : ℕ → X} {x : X} {Z : ℕ → Subvariety X}

/-- The height comparison is restricted to arithmetic numerical members. -/
def NumericalHeightBound (V : Variation M r) : Prop :=
  ∃ N : ℕ, ∀ Z ∈ V.data.numerical, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
    V.intrinsicHeight Z ≤ (2 + M.chartCost Z)^N

theorem NumericalHeightBound.subpower (h : V.NumericalHeightBound) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hz : ∀ a, Z a ∈ V.data.numerical) (ha : ∀ a, Chow.DefinedOverAlgebraics M.chow (Z a : Set X))
    (hc : Subpower I (M.chartCost ∘ Z) u) : Subpower I (V.intrinsicHeight ∘ Z) u := by
  obtain ⟨N,hN⟩ := h
  have hb := ((subpower_const hu 2).add hu hc).pow N
  intro k
  exact (hb k).mono fun a h => (Nat.pow_le_pow_left (hN _ (hz a) (ha a)) k).trans h

include hs hM hd in
theorem HasPointJetBounds.subpower_chartCost (h : V.HasPointJetBounds)
    (hI : (I : Filter ℕ) ≤ atTop) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hr : ∀ a, V.pointOrbitRank (y a) + 2 ≤ V.data.a (whole X))
    (ha : ∀ᶠ a in (I : Filter ℕ), M.pointsOf y a ∈ M.chartBounded (u a))
    (hh : ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (M.pointsOf y a) ≤ u a) :
    Subpower I (M.chartCost ∘ M.pointsOf y) u := by
  obtain ⟨c,hc⟩ := hM.exists_separated_tests
  obtain ⟨d,L,D,hD⟩ := h x
  obtain ⟨g,hg,hj⟩ := hD I u hI hu y hy hr c
  have hu' : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop := ⟨(Nat.cast_nonneg _).trans hg,hu⟩
  obtain ⟨b,B,hb,he,hm,hclose⟩ := hj.singleton_locus hs hM hd hu' hy (.of_forall hr) hh
  have hj' := (L.recovers.eventually_of_tendsto hy).mono fun a h => (h (mem_univ _)).1
  have hy' := ProjectiveModel.baseSamples_of_bounded_points hc hu hj' ha
  have ht : M.BaseSamples I u g L.j (M.pointsOf y) y := by
    refine ⟨hy'.mem,fun q hq h => ?_⟩
    obtain ⟨e,he,h⟩ := h
    exact hy'.test q hq ⟨e,hg.trans_lt he,h⟩
  have hby := B.residue_of_singleton he hM hu' hb ht hm (fun i => by
    simpa only [neg_sub] using (hclose i).neg)
  intro k
  filter_upwards [hby,he,(B.small hb hu hM).1 k] with a hby he h
  change M.chartCost (B.Y a)^k ≤ u a at h
  rw [he] at h
  simpa only [Function.comp_apply,ProjectiveModel.pointsOf,hby] using h

include hs hM hd in
theorem NumericalHeightBound.not_affine_growth (h : V.NumericalHeightBound)
    (hz : ∀ a, Z a ∈ V.data.numerical) (ha : ∀ a, Chow.DefinedOverAlgebraics M.chow (Z a : Set X)) :
    ¬ V.HasAffineWithinPower I Z := by
  rintro ⟨u,g,k,hu,hg,hpow,⟨e⟩⟩
  have hZ : ∀ a, Z a ∈ optima V.data.e (inside univ) := by
    have he : inside (univ : Set X) = univ := eq_univ_of_forall fun _ => subset_univ _
    rw [he,V.optima_curve_eq_insert_numerical hs hd]
    exact fun a => Or.inr (hz a)
  obtain ⟨_,hl⟩ := e.optimal_lowCuts ⟨hg,hu⟩ hM M.definedOverAlgebraics_univ (.of_forall hZ)
  have hh := h.subpower hu hz ha hl
  obtain ⟨a,ha,ha'⟩ := (((hl.max hh) (2*k+1)).and hpow).exists
  let b := max (M.chartCost (Z a)) (V.intrinsicHeight (Z a))
  have hb : 1 < b := (V.two_le_intrinsicHeight (Z a)).trans (le_max_right _ _)
  have he : b^(2*k+1) ≤ (b^2)^k := ha.trans ha'
  rw [← pow_mul] at he
  exact he.not_gt (pow_lt_pow_right₀ hb (by omega))

end
end ZilberPink.Coordinates.Variation
