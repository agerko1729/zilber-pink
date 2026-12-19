import ZilberPink.AffineConnected
import ZilberPink.ComplexTopology
import ZilberPink.LocalPlotCover
import ZilberPink.PrimeChartOpen
import ZilberPink.PrimeChartPlot
import ZilberPink.ZariskiDensity

/-!
# Classical connectedness of relative Zariski opens

In a chart meeting the open, one polynomial excludes both the
missing part of the model and the prescribed closed set. The
remaining affine principal open is connected and its image
is classically dense in the subvariety.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    (j : Fin n) (Z : Subvariety X) (h : ∃ x ∈ (Z : Set X), M.rep x j ≠ 0)

/-- Exclude the missing part of the locally closed model. -/
theorem exists_affinePiece_equation_at (x : X) (hxj : M.rep x j ≠ 0) :
    ∃ p : MvPolynomial (Fin n) ℂ, eval (M.chart j x) p ≠ 0 ∧
      ∀ w ∈ PrimeChart.locus (M.chartPrime j Z h), eval w p ≠ 0 → w ∈ M.affinePiece j Z := by
  obtain ⟨C, D, hC, hD, hmodel⟩ := M.locallyClosed
  obtain ⟨E, hE, hAE⟩ := (M.closed_iff _).mp Z.isClosed
  have hrep (y : X) : M.rep y ∈ C \ D :=
    (hmodel _ (M.nonzero y)).mpr ⟨y, 1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨F, hF⟩ := hD.1
  have hn : ¬ ∀ p ∈ F, eval (M.chart j x) p = 0 := fun hg =>
    (hrep x).2 ((M.cone_chart hxj hD).mpr (hF.symm ▸ hg))
  push Not at hn
  obtain ⟨p, hp, hp'⟩ := hn
  refine ⟨p, hp', fun w hs hw' => ?_⟩
  have hw : w ∉ D := by rw [hF]; exact fun hh => hw' (hh p hp)
  have hcone {A : Set (Vec n)} (ha : AlgebraicCone A) (hZ : ∀ y ∈ (Z : Set X), M.rep y ∈ A) :
      w ∈ A := by
    obtain ⟨T, ht⟩ := ha.1
    rw [ht]
    intro f hf
    apply hs f
    apply (M.mem_chartPrime j Z h _).mpr
    intro y hy hyj
    have hA := (M.cone_chart hyj ha).mp (hZ y hy)
    rw [ht] at hA
    exact hA f hf
  have hc := hcone hC (fun y _ => (hrep y).1)
  have he := hcone hE (fun _ hy => hAE.subset hy)
  have hwj : w j = 1 := by
    have hh := hs (MvPolynomial.X j - 1) ((M.mem_chartPrime j Z h _).mpr
      (by intro y _ hy; simp [chart, hy]))
    simpa only [map_sub, MvPolynomial.eval_X, map_one, sub_eq_zero] using hh
  have hn : w ≠ 0 := by
    intro hz
    rw [hz, Pi.zero_apply] at hwj
    exact zero_ne_one hwj
  obtain ⟨y, a, ha, hy⟩ := (hmodel w hn).mp ⟨hc, hw⟩
  have hj' : M.rep y j ≠ 0 := by
    have hh : a * M.rep y j = 1 := (congrFun hy j).symm.trans hwj
    exact right_ne_zero_of_mul (hh.trans_ne one_ne_zero)
  have hy' : M.chart j y = w := by
    funext i
    calc
      M.chart j y i = w i / w j := by rw [hy]; exact (mul_div_mul_left _ _ ha).symm
      _ = w i := by rw [hwj, div_one]
  refine ⟨y, ?_, hj', hy'⟩
  rw [hAE]
  exact (M.cone_chart hj' hE).mpr (hy' ▸ he)

theorem exists_affinePiece_equation :
    ∃ p : MvPolynomial (Fin n) ℂ, p ∉ (M.chartPrime j Z h).asIdeal ∧
      ∀ w ∈ PrimeChart.locus (M.chartPrime j Z h), eval w p ≠ 0 → w ∈ M.affinePiece j Z := by
  obtain ⟨x,hx,hj⟩ := show ∃ x ∈ (Z : Set X), M.rep x j ≠ 0 from h
  obtain ⟨p,hp,he⟩ := M.exists_affinePiece_equation_at j Z h x hj
  exact ⟨p,fun hm => hp ((M.mem_chartPrime j Z h _).mp hm x hx hj),he⟩

variable {j} {Y : Subvariety X} {D : Set X}

/-- In a standard chart, the inverse coordinate map on the image is continuous. -/
private theorem isPreconnected_of_chart {S : Set X} (hj : ∀ y ∈ S, M.rep y j ≠ 0)
    (hc : IsPreconnected (M.chart j '' S)) : IsPreconnected (M.value ⁻¹' S) := by
  let T := M.chart j '' S
  letI : PreconnectedSpace T := Subtype.preconnectedSpace hc
  choose g hg he using fun t : T => t.property
  have hcont : Continuous (M.point ∘ g) := by
    apply continuous_iff_continuousAt.mpr
    intro t U hU
    have hn := (M.eventually_point_iff (g t) (· ∈ U)).mp hU
    obtain ⟨W, hW, hw⟩ := hn.in_chart (hj _ (hg t))
    rw [he t] at hW
    change ∀ᶠ z in 𝓝 t, M.point (g z) ∈ U
    filter_upwards [(continuous_subtype_val.tendsto t).eventually hW] with z hz
    exact hw _ (hj _ (hg z)) ((he z).symm ▸ hz)
  have hr : range (M.point ∘ g) = M.value ⁻¹' S := by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩; exact hg t
    · intro y hy
      let t : T := ⟨M.chart j (M.value y), M.value y, hy, rfl⟩
      exact ⟨t, congrArg M.point (eq_of_chart_eq (hj _ (hg t)) (hj _ hy) (he t))⟩
  rw [← hr]
  exact isPreconnected_range hcont

/-- Relative Zariski opens of irreducible subvarieties are classically
preconnected. The open may be empty or contain singular points. -/
theorem isPreconnected_diff (hD : IsClosed D) : IsPreconnected (M.value ⁻¹' ((Y : Set X) \ D)) := by
  by_cases hn : (Y : Set X) ⊆ D
  · rw [diff_eq_empty.mpr hn, preimage_empty]; exact isPreconnected_empty
  obtain ⟨x, hx, _⟩ := not_subset.mp hn
  obtain ⟨j, hxj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! he
    exact M.nonzero x (funext he)
  have hj : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0 := ⟨x, hx, hxj⟩
  let P := M.chartPrime j Y hj
  obtain ⟨p, hp, hpc⟩ := M.exists_affinePiece_equation j Y hj
  obtain ⟨q, hq, hqd⟩ := M.exists_chart_separator hj hD hn
  let E := {y | M.rep y j ≠ 0 → eval (M.chart j y) (p * q) = 0}
  have hE : IsClosed E := M.isClosed_chart_equation j _
  have hde : D ⊆ E := fun y hy hyj => by rw [map_mul, hqd y hy hyj, mul_zero]
  have hne : ¬ (Y : Set X) ⊆ E := fun h =>
    (P.isPrime.mem_or_mem ((M.mem_chartPrime j Y hj _).mpr h)).elim hp hq
  let S := (Y : Set X) \ E
  have hs (y) (hy : y ∈ S) : M.rep y j ≠ 0 := fun h => hy.2 fun h' => (h' h).elim
  have heq : M.chart j '' S = {w | w ∈ PrimeChart.locus P ∧ eval w (p * q) ≠ 0} := by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨M.affinePiece_subset j Y hj ⟨y, hy.1, hs y hy, rfl⟩, fun h => hy.2 fun _ => h⟩
    · rintro ⟨hw, hv⟩
      have hp' : eval w p ≠ 0 := fun h => hv (by rw [map_mul, h, zero_mul])
      obtain ⟨y, hy, hyj, rfl⟩ := hpc w hw hp'
      exact ⟨y, ⟨hy, fun h => hv (h hyj)⟩, rfl⟩
  have hc := M.isPreconnected_of_chart hs (heq.symm ▸ PrimeChart.isPreconnected_locus_ne P (p * q))
  have hsub : S ⊆ (Y : Set X) \ D := fun _ h => ⟨h.1, fun h' => h.2 (hde h')⟩
  apply hc.subset_closure (preimage_mono hsub)
  rw [show S = (Y : Set X) \ E from rfl, M.closure_diff hE hne]
  exact preimage_mono diff_subset

theorem isPreconnected_subvariety (Y : Subvariety X) : IsPreconnected (M.value ⁻¹' (Y : Set X)) := by
  simpa only [diff_empty] using M.isPreconnected_diff (Y := Y) isClosed_empty

theorem classicallyConnected [IrreducibleSpace X] : M.ClassicallyConnected :=
  M.preconnectedSpace_points_iff.mp
    (preconnectedSpace_iff_univ.mpr (M.isPreconnected_subvariety (whole X)))

/-- A regular relative Zariski open admits a connected analytic cover. -/
theorem analyticCover_diff (hD : IsClosed D)
    (hp : ∀ y ∈ (Y : Set X), y ∉ D → ∃ d, Nonempty (M.LocalPlot (Y : Set X) y d)) :
    AnalyticCover M ((Y : Set X) \ D) := by
  apply analyticCover_of_localPlots (M.isPreconnected_diff hD)
  rintro x ⟨hx, hxD⟩
  obtain ⟨d, ⟨P⟩⟩ := hp x hx hxD
  have hnear := M.near_of_isOpen hD.isOpen_compl hxD
  refine ⟨d, ⟨⟨P.j, P.g, P.q, P.plot, P.center, ?_, P.analytic, P.origin, ?_⟩⟩⟩
  · exact P.lands.and (P.plot.eventually_of_near (P.center.symm ▸ hnear))
  · exact P.recovers.mono fun _ hy h => hy h.1

/-- Shrink any nonempty relative Zariski open to one admitting
a connected analytic cover. -/
theorem exists_analyticCover_diff_subset (hD : IsClosed D) (hn : ¬ (Y : Set X) ⊆ D) :
    ∃ E : Set X, IsClosed E ∧ D ⊆ E ∧ ¬ (Y : Set X) ⊆ E ∧
      AnalyticCover M ((Y : Set X) \ E) := by
  obtain ⟨x, hx⟩ := Y.isIrreducible.nonempty
  obtain ⟨j, hxj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! he
    exact M.nonzero x (funext he)
  have hj : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0 := ⟨x, hx, hxj⟩
  obtain ⟨d, q, _, hq, hc⟩ := PrimeChart.exists_chart_coheight (M.chartPrime j Y hj)
  let E := {y | M.rep y j ≠ 0 → eval (M.chart j y) q = 0}
  have hE : IsClosed E := M.isClosed_chart_equation j q
  have hne : ¬ (Y : Set X) ⊆ D ∪ E := fun hh =>
    hq ((M.mem_chartPrime j Y hj q).mpr ((isPreirreducible_iff_isClosed_union_isClosed.mp
      Y.isIrreducible.2 _ _ hD hE hh).resolve_left hn))
  refine ⟨D ∪ E, hD.union hE, subset_union_left, hne, M.analyticCover_diff (hD.union hE) ?_⟩
  intro y hy h
  have hyj : M.rep y j ≠ 0 := fun he => h (Or.inr fun hv => (hv he).elim)
  have hq' : eval (M.chart j y) q ≠ 0 := fun he => h (Or.inr fun _ => he)
  obtain ⟨c⟩ := hc _ (M.affinePiece_subset j Y hj ⟨y, hy, hyj, rfl⟩) hq'
  obtain ⟨P⟩ := M.immersedPlot_of_chart hyj c
  exact ⟨d, ⟨P.toLocalPlot⟩⟩

theorem exists_analyticCover_diff (Y : Subvariety X) :
    ∃ D : Set X, IsClosed D ∧ ¬ (Y : Set X) ⊆ D ∧ AnalyticCover M ((Y : Set X) \ D) := by
  obtain ⟨D, hD, _, hn, hc⟩ := M.exists_analyticCover_diff_subset (Y := Y)
    isClosed_empty (fun h => Y.isIrreducible.nonempty.ne_empty (subset_empty_iff.mp h))
  exact ⟨D, hD, hn, hc⟩

end ZilberPink.Coordinates.ProjectiveModel
