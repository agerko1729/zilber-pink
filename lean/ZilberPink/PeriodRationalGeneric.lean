import ZilberPink.PeriodRationalCandidates
import ZilberPink.GenericFibers
import ZilberPink.UFCompactChart
import ZilberPink.SPRegular

/-!
# Rational functions on a nonempty Zariski open

Complex points cannot be covered by countably many proper
algebraic subsets. Thus one constructible test in a countable
cover of an open chart holds on a nonempty open subset.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set AffineTest MvPolynomial
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    (M : ProjectiveModel X n) {j : Fin n} {U : Set X}

theorem locallyCompactSpace_points : LocallyCompactSpace M.Points := by
  constructor
  intro x U hU
  obtain ⟨W,hW,he,hc⟩ := M.exists_compact_inter (Y := whole X) (x := M.value x) (mem_univ _) hU
  exact ⟨W,hW,he,by simpa only [show (whole X : Set X) = univ from rfl,preimage_univ,inter_univ] using hc⟩

theorem open_of_countable_tests {I : Type} [Countable I] {S : I → Set (Vec n)}
    (ho : IsOpen U) (hn : U.Nonempty) (hj : ∀ x ∈ U, M.rep x j ≠ 0)
    (hS : ∀ i, Test (S i)) (h : ∀ x ∈ U, ∃ i, M.chart j x ∈ S i) :
    ∃ (i : I) (W : Set X), IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧ ∀ x ∈ W, M.chart j x ∈ S i := by
  classical
  letI := M.locallyCompactSpace_points
  choose F hF using fun i => (hS i).basic
  let P := ⋃ i, ⋃ a : ↥(F i), range a.val.g
  have hP : P.Countable := countable_iUnion fun _ => countable_iUnion fun _ => countable_range _
  let Z := fun p : Poly (Fin n) => {x | M.rep x j ≠ 0 → eval (M.chart j x) p = 0}
  let T := insert Uᶜ (Z '' {p ∈ P | ¬ U ⊆ Z p})
  have hT : T.Countable := ((hP.mono (fun _ h => h.1)).image Z).insert _
  have he : ∀ D ∈ T, IsClosed D ∧ ¬ (whole X : Set X) ⊆ D := by
    rintro D (rfl | ⟨p,⟨_,hp⟩,rfl⟩)
    · obtain ⟨x,hx⟩ := hn
      exact ⟨ho.isClosed_compl,fun h => h (mem_univ x) hx⟩
    exact ⟨M.isClosed_chart_equation j p,fun h => hp ((subset_univ U).trans h)⟩
  obtain ⟨x,_,hx⟩ := M.exists_avoiding_countable (whole X) hT he
  have hu : x ∈ U := by
    by_contra h
    exact hx (mem_sUnion.mpr ⟨_,mem_insert ..,h⟩)
  obtain ⟨i,hi⟩ := h x hu
  obtain ⟨c,hc,hg,hf⟩ := (hF i _).mp hi
  have hall (k : Fin c.n) : U ⊆ Z (c.g k) := by
    by_contra h
    have hm : c.g k ∈ P := mem_iUnion₂.mpr ⟨i,⟨c,hc⟩,mem_range_self k⟩
    exact hx (mem_sUnion.mpr ⟨_,mem_insert_of_mem _ ⟨_,⟨hm,h⟩,rfl⟩,fun _ => hg k⟩)
  refine ⟨i,U \ Z c.f,ho.sdiff (M.isClosed_chart_equation _ _),⟨x,hu,fun h => hf (h (hj x hu))⟩,
    diff_subset,fun y hy => (hF i _).mpr ⟨c,hc,fun k => hall k hy.1 (hj _ hy.1),?_⟩⟩
  exact fun h => hy.2 (fun _ => h)

theorem rational_of_test {f : X → ℂ} {S : Set (Fin n ⊕ Unit → ℂ)}
    (ho : IsOpen U) (hn : U.Nonempty) (hj : ∀ x ∈ U, M.rep x j ≠ 0)
    (hS : Test S) (he : ∀ x ∈ U, ∀ z, attach (M.chart j x) z ∈ S ↔ z = f x) :
    ∃ (W : Set X) (p : Poly (Fin n) × Poly (Fin n)), IsOpen W ∧ W.Nonempty ∧ W ⊆ U ∧
      ∀ x ∈ W, eval (M.chart j x) p.2 ≠ 0 ∧ f x = eval (M.chart j x) p.1 / eval (M.chart j x) p.2 := by
  obtain ⟨A,hA,ha⟩ := hS.candidates
  letI : Countable A := hA.to_subtype
  let T := fun p : A => {x | eval x p.val.2 ≠ 0 ∧ attach x (eval x p.val.1 / eval x p.val.2) ∈ S}
  have ht : ∀ x ∈ U, ∃ p, M.chart j x ∈ T p := by
    intro x hx
    obtain ⟨p,hp,hn,eq⟩ := ha _ _ (he x hx)
    exact ⟨⟨p,hp⟩,hn,(he x hx _).mpr eq.symm⟩
  obtain ⟨p,W,hW,hw,hle,hh⟩ := M.open_of_countable_tests (S := T) ho hn hj (fun p => hS.matches p.val) ht
  exact ⟨W,p.val,hW,hw,hle,fun x hx => ⟨(hh x hx).1,((he x (hle hx) _).mp (hh x hx).2).symm⟩⟩

end ZilberPink.Coordinates.ProjectiveModel
