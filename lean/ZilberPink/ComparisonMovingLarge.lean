import ZilberPink.ComparisonMovingPattern
import ZilberPink.ComparisonMovingPart

/-!
# Large matches force the arithmetic part of a complex graph

For a pair related on an arithmetic subvariety, a point exceeding
the fixed transcendental index bound is a classical limit of
arithmetic inputs at which both invariants are algebraic.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates Set Filter CM
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (A B : UpperCharts M) (hs : M.Smooth)

include hs

theorem isClosed_boundedMatch (N : ℕ) : IsClosed {x | BoundedMatch (A.value x x) (B.value x x) N} := by
  have he : {x | BoundedMatch (A.value x x) (B.value x x) N} =
      ⋃ k ∈ Ioc 0 N, Corresponds A B k := by
    ext x
    rw [mem_iUnion₂]
    have h₁ := A.pos x x (A.covers x)
    have h₂ := B.pos x x (B.covers x)
    constructor
    · rintro ⟨k,hk,hN,ha⟩
      exact ⟨k,⟨hk,hN⟩,(correspondence_iff_matches hk h₁ h₂).mpr ha⟩
    rintro ⟨k,⟨hk,hN⟩,ha⟩
    exact ⟨k,hk,hN,(correspondence_iff_matches hk h₁ h₂).mp ha⟩
  rw [he]
  exact (finite_Ioc 0 N).isClosed_biUnion fun k hk => isClosed_corresponds A B hs hk.1

theorem bounded_or_arithmetic_part (hM : M.StableOverAlgebraics) :
    ∃ N : ℕ, ∀ {Z : Subvariety X} {x : X}, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      x ∈ (Z : Set X) → (∀ y ∈ (Z : Set X), Factors.Related (A.value y y) (B.value y y)) →
      BoundedMatch (A.value x x) (B.value x x) N ∨
        x ∈ M.AlgebraicGraphPart A.jValue ∧ x ∈ M.AlgebraicGraphPart B.jValue := by
  obtain ⟨N,hN⟩ := trans_match hM (A.isClosed_jValue_graph hs) (B.isClosed_jValue_graph hs)
  refine ⟨N,fun {Z x} hZ hx hr => ?_⟩
  by_cases hb : BoundedMatch (A.value x x) (B.value x x) N
  · exact Or.inl hb
  right
  have hj : ∃ j, M.rep x j ≠ 0 := by
    by_contra! h
    exact M.nonzero x (funext h)
  obtain ⟨j,hj⟩ := hj
  obtain ⟨t,ha,ht⟩ := hM.exists_algebraicPoint_seq hZ hx hj
  have hd := M.tendsto_point_of_chart hj (Eventually.of_forall fun i => (ha i).2.1) ht
  have hc := (isClosed_boundedMatch A B hs N).preimage M.continuous_value
  have hm : ∀ᶠ i in atTop, IsAlgebraic ℚ (A.jValue (t i)) ∧ IsAlgebraic ℚ (B.jValue (t i)) := by
    filter_upwards [hd.eventually (hc.isOpen_compl.mem_nhds hb)] with i hi
    by_contra hn
    have h₁ := hM.closure_defined_of_algebraicPoint (S:={t i}) (fun y hy => hy.symm ▸ (ha i).2.2)
    letI := M.t1
    rw [closure_singleton] at h₁
    exact hi (hN _ h₁ (not_and_or.mp hn) (A.pos _ _ (A.covers _)) (B.pos _ _ (B.covers _)) rfl rfl (hr _ (ha i).1))
  have hh (C : UpperCharts M) (h : ∀ᶠ i in atTop, IsAlgebraic ℚ (C.jValue (t i))) :
      x ∈ M.AlgebraicGraphPart C.jValue :=
    ⟨M.point x,mem_closure_of_tendsto hd (h.mono fun i hi => ⟨(ha i).2.2,hi⟩),rfl⟩
  exact ⟨hh A (hm.mono fun _ h => h.1),hh B (hm.mono fun _ h => h.2)⟩

end
end ZilberPink.Legendre.IsogenyHeight
