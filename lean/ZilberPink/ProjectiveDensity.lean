import ZilberPink.ArithmeticDensity
import ZilberPink.OrbitSpecialization

/-!
# Algebraic points in projective charts

Near the chart of a point on a stable model, every specialization
over the algebraic numbers represents a point of the model. The
excluded cone is classically closed and can be avoided locally.
The same argument preserves membership in a closed arithmetic locus.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (h : M.StableOverAlgebraics) {A : Set X} {x : X} {j : Fin n}

theorem chart_act (σ : ArithmeticAut) (hj : M.rep x j ≠ 0) :
    M.rep (h.act σ x) j ≠ 0 ∧ M.chart j (h.act σ x) = σ ∘ M.chart j x := by
  obtain ⟨c, hc, he⟩ := h.act_spec σ x
  constructor
  · rw [he]
    exact mul_ne_zero hc (show σ (M.rep x j) ≠ 0 by simpa using hj)
  · funext i
    simp only [chart, he, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      mul_div_mul_left _ _ hc, map_div₀]

include h in
/-- All sufficiently close specializations of the chart coordinates
remain on the given locus in the same chart. -/
theorem eventually_chart_of_specializes (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hx : x ∈ A) (hj : M.rep x j ≠ 0) :
    ∀ᶠ w in 𝓝 (M.chart j x), Specialization.Specializes (M.chart j x) w →
      ∃ y ∈ A, M.rep y j ≠ 0 ∧ M.chart j y = w := by
  have hclosed := M.isClosed_of_described (Chow.described_of_definedOverAlgebraics
    (M.coordinates_pos x) hA)
  obtain ⟨C, D, hC, hD, hmodel⟩ := M.locallyClosed
  obtain ⟨E, hE, hAE⟩ := (M.closed_iff A).mp hclosed
  have hrep (y : X) : M.rep y ∈ C \ D :=
    (hmodel _ (M.nonzero y)).mpr ⟨y, 1, one_ne_zero, (one_smul _ _).symm⟩
  have horb (σ : ArithmeticAut) : σ ∘ M.chart j x ∈ C ∧ σ ∘ M.chart j x ∈ E := by
    obtain ⟨hj', he⟩ := h.chart_act σ hj
    rw [← he]
    have hm : h.act σ x ∈ A := (h.image_eq_of_definedOverAlgebraics hA σ).subset ⟨x, hx, rfl⟩
    rw [hAE] at hm
    exact ⟨(M.cone_chart hj' hC).mp (hrep _).1, (M.cone_chart hj' hE).mp hm⟩
  have hd : M.chart j x ∈ Dᶜ := fun hd => (hrep x).2 ((M.cone_chart hj hD).mpr hd)
  filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hd] with w hw hs
  have hc := Specialization.mem_cone_of_conjugates hs hC fun σ => (horb σ).1
  have he := Specialization.mem_cone_of_conjugates hs hE fun σ => (horb σ).2
  have hwj : w j = 1 := by
    have hh := hs (MvPolynomial.X j - 1)
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_one,
      sub_eq_zero] at hh
    exact hh (div_self hj)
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

include h in
/-- Every classical chart neighborhood of a point of a closed arithmetic
locus contains a projective algebraic point of the same locus. -/
theorem exists_algebraicPoint_in_chart (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hx : x ∈ A) (hj : M.rep x j ≠ 0) {U : Set (Vec n)} (hU : U ∈ 𝓝 (M.chart j x)) :
    ∃ y ∈ A, M.rep y j ≠ 0 ∧ M.chart j y ∈ U ∧ M.AlgebraicPoint y := by
  have hl := h.eventually_chart_of_specializes hA hx hj
  have hd := Specialization.algebraic_dense (M.chart j x)
  obtain ⟨w, ⟨hw, hr⟩, ha, hs⟩ := mem_closure_iff_nhds.mp hd _ (inter_mem hU hl)
  obtain ⟨y, hy, hj', he⟩ := hr hs
  exact ⟨y, hy, hj', he ▸ hw, M.algebraicPoint_of_chart hj' (he ▸ ha)⟩

include h in
/-- The approximating sequence stays on the arithmetic locus in the
same standard chart. -/
theorem exists_algebraicPoint_seq (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hx : x ∈ A) (hj : M.rep x j ≠ 0) :
    ∃ t : ℕ → X, (∀ i, t i ∈ A ∧ M.rep (t i) j ≠ 0 ∧ M.AlgebraicPoint (t i)) ∧
      Tendsto (M.chart j ∘ t) atTop (𝓝 (M.chart j x)) := by
  let S := {y ∈ A | M.rep y j ≠ 0 ∧ M.AlgebraicPoint y}
  have hc : M.chart j x ∈ closure (M.chart j '' S) := by
    refine mem_closure_iff_nhds.mpr fun U hU => ?_
    obtain ⟨y, hy, hj', hUy, ha⟩ := h.exists_algebraicPoint_in_chart hA hx hj hU
    exact ⟨_, hUy, y, ⟨hy, hj', ha⟩, rfl⟩
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp hc
  choose t ht' he using hw
  exact ⟨t, ht', (show M.chart j ∘ t = w from funext he).symm ▸ ht⟩

include h in
/-- Zariski closure in the given quasi-projective model. -/
theorem closure_algebraicPoints (hA : Chow.DefinedOverAlgebraics M.chow A) :
    closure {y ∈ A | M.AlgebraicPoint y} = A := by
  refine Subset.antisymm (closure_minimal (fun _ hy => hy.1) ?_) ?_
  · rcases A.eq_empty_or_nonempty with rfl | ⟨x, _⟩
    · exact isClosed_empty
    · exact M.isClosed_of_described (Chow.described_of_definedOverAlgebraics
        (M.coordinates_pos x) hA)
  · intro x hx
    obtain ⟨j, hj⟩ : ∃ j, M.rep x j ≠ 0 := by
      by_contra! he
      exact M.nonzero x (funext he)
    obtain ⟨t, ht, hu⟩ := h.exists_algebraicPoint_seq hA hx hj
    exact M.mem_closed_of_chart_tendsto hj (Eventually.of_forall fun i => (ht i).2.1) hu
      isClosed_closure (Eventually.of_forall fun i => subset_closure ⟨(ht i).1, (ht i).2.2⟩)

end ZilberPink.Coordinates.ProjectiveModel.StableOverAlgebraics
