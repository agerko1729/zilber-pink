import ZilberPink.PointMotionTransport
import ZilberPink.PointMotionChart

/-!
# Arithmetic references for a negligibly displaced sector sample

The comparison scale can be any fixed polynomial enlargement
of the budget of the separated sheets. It is unnecessary to
assume that the rounded points are themselves in the sector.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)


namespace SectorJetData

variable {V} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X}
    (E : V.SectorJetData I u g Z) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)


variable {x : X} {m c d : ℕ} {b : ℕ → X} {v : ℕ → ℕ}

private theorem shrink_order {t : ℕ → ℝ} {κ : ℝ} (hv : Tendsto v (I : Filter ℕ) atTop)
    (hg : 0 ≤ g) (hκ : d*(g+1) ≤ κ) (hd : ∀ᶠ a in (I : Filter ℕ), u a ≤ v a^d)
    (ht : NegligibleNorm I v κ t) : NegligibleNorm I u g t := by
  obtain ⟨p,hp,ht⟩ := ht
  refine ⟨g+1,lt_add_one _,?_⟩
  filter_upwards [hd,ht,hv.eventually (eventually_ge_atTop 1)] with a hd ht hv
  refine ht.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  calc
    (u a:ℝ)^(g+1) ≤ ((v a:ℝ)^d)^(g+1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hd) (by linarith)
    _ = (v a:ℝ)^((d:ℝ)*(g+1)) := by rw [Real.rpow_mul (by positivity),Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hv) (hκ.trans hp.le)

include hu in
theorem nearby_of_displacement (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    {A : Set X} (hA : V.HasPointHeightWitnesses A) (hz : ∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A))
    (hc : ∀ a, M.chartCost (Z a) ≤ u a) (hv : Tendsto v (I : Filter ℕ) atTop)
    (hd : ∀ᶠ a in (I : Filter ℕ), v a ≤ u a ∧ u a ≤ v a^d)
    (hb : ∀ᶠ a in (I : Filter ℕ), M.SeparatedSheet (Z a) (v a) (v a ^ c) (b a))
    (hj : ∀ᶠ a in (I : Filter ℕ), M.rep (b a) E.j ≠ 0)
    (he : ∀ i, Negligible I v c (fun a => M.chart E.j (b a) i - M.chart E.j (E.y a) i))
    (hm : E.MarkedMetric x m) : E.NearbyReferenceBounds := by
  have hchart := hj.and (E.base.mem.mono fun _ h => h.2)
  obtain ⟨k,hk,he'⟩ := ProjectiveModel.exists_bounded_displacement ⟨Nat.cast_nonneg c,hv⟩ hchart he
  let κ := max (c:ℝ) (d*(g+1))
  have hy := (E.base.mem.and hk).mono fun _ h => And.intro h.1.1 h.2.2.2
  obtain ⟨w,t,N,ht,hw⟩ := ProjectiveModel.exists_arithmetic_disk hM hv (g := κ) (le_max_left _ _)
    hb (hk.mono fun _ h => ⟨h.1,h.2.1⟩) hy he'
  have ht' : NegligibleNorm I u g t := shrink_order hv hu.1 (le_max_right _ _) (hd.mono fun _ h => h.2) ht
  obtain ⟨R,hR,hγ⟩ := E.exists_marked_near_disk hu hs hm ht' (hw.mono fun _ h => h.2.2)
  refine E.nearby_of_arithmetic_metric hu hs hA hz hc (N := N) (y := w) (x := x) (m := m+1) hR ?_
  filter_upwards [hw,hγ,hd] with a hw hγ hd
  exact ⟨hw.1,M.chartBounded_mono (Nat.pow_le_pow_left hd.1 N) hw.2.1,hγ⟩

end SectorJetData
end
end ZilberPink.Coordinates.Variation
