import ZilberPink.AAESubmersion
import ZilberPink.AAETangent
import ZilberPink.AAZRing

/-!
# Rank of polynomial differential rows on a smooth prime germ

The tangent fields, whose values span the chart differential,
have low height. Multiplying by a low polynomial matrix allows
one to test the rank of the composite by low minors.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Separation Coordinates MvPolynomial Module
open scoped Topology
noncomputable section

variable {n m : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec m}
    (G : MaximalSystem L u z) (hu : Tendsto u (L : Filter ℕ) atTop)
    {A : ℕ → Matrix (Fin n) (Fin m) (JetRing m)}

include hu in
theorem near_rank_eq (hA : LowMatrix L u A) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ y in 𝓝 (z a), y ∈ PrimeChart.locus (G.prime a) →
      ((A a).map (eval y)).rank = ((A a).map (eval (z a))).rank := by
  obtain ⟨b,hb,hp⟩ := exists_common_budget hu (fun jk : Fin n × Fin m => hA.entry jk.1 jk.2)
  filter_upwards [hp,G.all_tests hu (subpower_projectionCost (n := m) hu (hb.add hu (subpower_const hu n)))] with a hp ht
  obtain ⟨K,hK,D,hr,hD,hd,hp⟩ := hp
  letI := hK
  have hb : b a ≤ b a+n := Nat.le_add_right ..
  exact eventually_rank_of_tests (hr.trans hb) hD (hd.trans (Nat.pow_le_pow_right (by decide) hb)) ht
    (A a) (by rw [Fintype.card_fin]; omega) (fun j k => ⟨(hp (j,k)).1.trans hb,(hp (j,k)).2.mono hb⟩)

include hu in
theorem low_tangent_matrix : LowMatrix L u (fun a => projectedFields id G.s (G.p a)) := by
  apply lowMatrix_of_entries hu
  intro j k
  by_cases h : k ∈ G.s
  · simpa only [projectedFields,tangentFields,if_pos h,Pi.zero_apply] using lowHeight_zero (I := Fin m) hu
  simpa only [projectedFields,tangentFields,if_neg h,id_eq] using G.low_fields hu k j

include hu in
theorem rank_on_chart (hA : LowMatrix L u A) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ t in 𝓝 0,
      let C := G.chart a
      let H := fun v => (((A a).map (eval (C.c v))).mulVecLin.comp (fderiv ℂ C.c v).toLinearMap).range
      finrank ℂ (H t) = finrank ℂ (H 0) := by
  let B := fun a => A a * projectedFields id G.s (G.p a)
  have hB : LowMatrix L u B := lowMatrix_of_entries hu fun i j =>
    LowHeight.sum Finset.univ (fun k => (hA.entry i k).mul ((G.low_tangent_matrix hu).entry k j) hu) hu
  filter_upwards [G.near_rank_eq hu hB,G.system.zero] with a hr hz
  let C := G.chart a
  have ht : Tendsto C.c (𝓝 0) (𝓝 (z a)) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have he : ∀ᶠ t in 𝓝 0,
      (((A a).map (eval (C.c t))).mulVecLin.comp (fderiv ℂ C.c t).toLinearMap).range =
        ((B a).map (eval (C.c t))).mulVecLin.range := by
    filter_upwards [C.projected_range id] with t h
    change (fderiv ℂ C.c t).toLinearMap.range = _ at h
    rw [show B a = A a * projectedFields id G.s (G.p a) from rfl,Matrix.map_mul,Matrix.mulVecLin_mul,
      LinearMap.range_comp,LinearMap.range_comp,h]
  filter_upwards [ht.eventually hr,C.eventually_locus hz,he] with t hr hl h
  change finrank ℂ (((A a).map (eval (C.c t))).mulVecLin.comp (fderiv ℂ C.c t).toLinearMap).range =
    finrank ℂ (((A a).map (eval (C.c 0))).mulVecLin.comp (fderiv ℂ C.c 0).toLinearMap).range
  rw [h,he.self_of_nhds,C.center]
  exact hr hl

end
end ZilberPink.Precision.Locus.MaximalSystem
