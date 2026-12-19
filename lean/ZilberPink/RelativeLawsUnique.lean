import ZilberPink.RelativeLawsExtend

/-!
# Uniqueness and continuity of the extended directed tests
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace RelativeLaws
variable {X : Type*} [PseudoMetricSpace X] (P : RelativeLaws X)

theorem continuous_test (s : ℝ) : Continuous (fun p : X × X => (P.law p.1 p.2).test false s) := by
  apply Metric.continuous_iff.mpr
  intro p ε hε
  refine ⟨ε/2,half_pos hε,fun q h => ?_⟩
  rw [Prod.dist_eq,max_lt_iff] at h
  rw [Real.dist_eq]
  exact (P.compare q.1 q.2 p.1 p.2 s).trans_lt (by linarith only [h.1,h.2])

theorem eq_of_dense {Z : Type*} {f : Z → X} (Q : RelativeLaws X) (h : DenseRange f)
    (he : ∀ a b, P.law (f a) (f b) = Q.law (f a) (f b)) : P = Q := by
  have hl : P.law = Q.law := by
    funext a b
    refine Law.ext_test fun t => ?_
    refine h.induction_on₂ (p := fun x y => (P.law x y).test false t = (Q.law x y).test false t)
      (isClosed_eq (P.continuous_test t) (Q.continuous_test t)) (fun x y => ?_) a b
    exact congrArg (fun R : Law => R.test false t) (he x y)
  cases P
  cases Q
  cases hl
  rfl

theorem unique_extension {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (hd : DenseRange f) :
    ∃! Q : RelativeLaws Y, ∀ x y, Q.law (f x) (f y) = P.law x y := by
  obtain ⟨Q,hQ⟩ := P.exists_extension hf hd
  exact ⟨Q,hQ,fun T hT => T.eq_of_dense Q hd (fun x y => (hT x y).trans (hQ x y).symm)⟩

end RelativeLaws

end
end ZilberPink.Transport
