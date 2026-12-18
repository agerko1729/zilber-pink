import ZilberPink.ArithmeticClosure
import ZilberPink.Continuation
import ZilberPink.ProjectiveCompact

/-!
# Arithmetic closure of limits of algebraic points

The Zariski closure of any set of algebraic points descends, because
the arithmetic automorphisms fix the points. Thus the closure also
contains the arithmetic closure of any limit in an affine chart.

Outside a countable union of proper closed loci on a subvariety, the
arithmetic closure of one point is the arithmetic envelope of the
subvariety. Such points are dense in every chart of an analytic cover.
-/

namespace ZilberPink

open Set Filter
open scoped Topology

theorem Chow.described_countable {P : Type} (T : Chow.Presentation P) :
    (Chow.described T).Countable :=
  countable_iUnion fun k => (Chow.bounded_finite T k).countable

namespace Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

/-- A projective point over the algebraic numbers. The chosen lift
need only be algebraic after multiplying by a nonzero scalar. -/
def AlgebraicPoint (x : X) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ j, IsAlgebraic ℚ (c * M.rep x j)

theorem algebraicPoint_of_chart {x : X} {j : Fin n} (hj : M.rep x j ≠ 0)
    (ha : ∀ i, IsAlgebraic ℚ (M.chart j x i)) : M.AlgebraicPoint x := by
  refine ⟨(M.rep x j)⁻¹, inv_ne_zero hj, fun i => ?_⟩
  simpa only [chart, div_eq_inv_mul] using ha i

theorem mem_closed_of_chart_tendsto {I : Type*} {l : Filter I} [l.NeBot] {t : I → X}
    {x : X} {j : Fin n} (hxj : M.rep x j ≠ 0) (hj : ∀ᶠ i in l, M.rep (t i) j ≠ 0)
    (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x)))
    {A : Set X} (hA : IsClosed A) (ha : ∀ᶠ i in l, t i ∈ A) : x ∈ A := by
  obtain ⟨C, hC, rfl⟩ := (M.closed_iff A).mp hA
  apply (M.cone_chart hxj hC).mpr
  apply hC.isClosed.mem_of_tendsto ht
  filter_upwards [hj, ha] with i hi hai
  exact (M.cone_chart hi hC).mp hai

/-- Closed arithmetic loci whose intersections with the set are proper. -/
def arithmeticExceptional (Y : Set X) : Set (Set X) :=
  {A ∈ Chow.described M.chow | ¬ Y ⊆ A}

theorem arithmeticExceptional_countable (Y : Set X) : (M.arithmeticExceptional Y).Countable :=
  (Chow.described_countable M.chow).mono (fun _ h => h.1)

theorem arithmeticClosure_singleton_eq {Y : Set X} {x : X} (hx : x ∈ Y)
    (he : x ∉ ⋃₀ M.arithmeticExceptional Y) :
    M.arithmeticClosure {x} = M.arithmeticClosure Y := by
  refine Subset.antisymm (M.arithmeticClosure_mono (singleton_subset_iff.mpr hx)) ?_
  apply subset_sInter
  rintro A ⟨ha, hxa⟩
  apply M.arithmeticClosure_minimal ha
  by_contra hn
  exact he ⟨A, ⟨Chow.described_of_definedOverAlgebraics (M.coordinates_pos x) ha, hn⟩,
    hxa (mem_singleton x)⟩

theorem dense_arithmeticClosure_singleton {Y : Set X} (C : ConnectedPlotCover Y)
    (hc : C.Analytic M) (i : C.index) :
    Dense {t : (C.chart i).U | M.arithmeticClosure {(C.chart i).f t} = M.arithmeticClosure Y} := by
  haveI : BaireSpace (C.chart i).U := (hc i).1.baireSpace
  let S := M.arithmeticExceptional Y
  haveI : Countable S := (M.arithmeticExceptional_countable Y).to_subtype
  let V (A : S) := {t : (C.chart i).U | (C.chart i).f t ∉ A.val}
  have hV (A : S) : IsOpen (V A) ∧ Dense (V A) :=
    C.dense_avoid hc (M.isClosed_of_described A.property.1) A.property.2 i
  have hd := dense_iInter_of_isOpen (fun A => (hV A).1) (fun A => (hV A).2)
  refine hd.mono (fun t ht => M.arithmeticClosure_singleton_eq (C.lands i t.property) ?_)
  rintro ⟨A, hA, hx⟩
  exact (mem_iInter.mp ht ⟨A, hA⟩) hx

namespace StableOverAlgebraics

variable {M} (h : M.StableOverAlgebraics)

theorem act_of_algebraicPoint (σ : ArithmeticAut) {x : X} (hx : M.AlgebraicPoint x) :
    h.act σ x = x := by
  obtain ⟨c, hc, ha⟩ := hx
  apply h.act_eq_of_rep σ x x (div_ne_zero (show σ c ≠ 0 by simpa using hc) hc)
  funext j
  change M.rep x j = (σ c / c) * σ (M.rep x j)
  rw [div_mul_eq_mul_div, ← map_mul, ArithmeticAut.fix σ (ha j), mul_div_cancel_left₀ _ hc]

include h in
theorem closure_defined_of_algebraicPoint {S : Set X} (hs : ∀ x ∈ S, M.AlgebraicPoint x) :
    Chow.DefinedOverAlgebraics M.chow (closure S) := by
  apply (h.definedOverAlgebraics_iff_invariant isClosed_closure).mpr
  intro σ
  have he : h.act σ '' S = S := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rwa [h.act_of_algebraicPoint σ (hs x hx)]
    · exact fun x hx => ⟨x, hx, h.act_of_algebraicPoint σ (hs x hx)⟩
  rw [(h.act σ).image_closure, he]

include h in
theorem arithmeticClosure_subset_of_tendsto {I : Type*} {l : Filter I} [l.NeBot] {t : I → X}
    {x : X} {j : Fin n} (hxj : M.rep x j ≠ 0) (hj : ∀ᶠ i in l, M.rep (t i) j ≠ 0)
    (ht : Tendsto (M.chart j ∘ t) l (𝓝 (M.chart j x))) (hq : ∀ᶠ i in l, M.AlgebraicPoint (t i))
    {A : Set X} (hA : IsClosed A) (ha : ∀ᶠ i in l, t i ∈ A) :
    M.arithmeticClosure {x} ⊆ A := by
  let S := {y ∈ A | M.AlgebraicPoint y}
  have he : ∀ᶠ i in l, t i ∈ closure S := (ha.and hq).mono fun _ hi => subset_closure hi
  have hx := M.mem_closed_of_chart_tendsto hxj hj ht isClosed_closure he
  have hd := h.closure_defined_of_algebraicPoint (S := S) (fun _ hy => hy.2)
  exact (M.arithmeticClosure_minimal hd (singleton_subset_iff.mpr hx)).trans
    (closure_minimal (fun _ hy => hy.1) hA)

theorem exists_arithmeticClosure_eq_envelope {Z : Subvariety X}
    (hc : AnalyticCover M (Z : Set X)) :
    ∃ x ∈ (Z : Set X), M.arithmeticClosure {x} = (h.envelope Z : Set X) := by
  obtain ⟨C, hC⟩ := hc
  obtain ⟨y, hy⟩ := Z.isIrreducible.nonempty
  obtain ⟨i, t, ht, _⟩ := C.covers hy
  haveI : Nonempty (C.chart i).U := ⟨⟨t, ht⟩⟩
  obtain ⟨u, hu⟩ := (M.dense_arithmeticClosure_singleton C hC i).nonempty
  exact ⟨_, C.lands i u.property, hu⟩

end StableOverAlgebraics
end Coordinates.ProjectiveModel
end ZilberPink
