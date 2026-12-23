import ZilberPink.RelativeLawsDense

/-!
# Uniqueness and continuity of the extended directed tests
-/

/-!
## Extension of directed distance laws across any dense isometry
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace RelativeLaws
variable {X : Type*} [PseudoMetricSpace X] (P : RelativeLaws X)

variable {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (hd : DenseRange f)

include hf hd in
theorem exists_extension :
    ∃ Q : RelativeLaws Y, ∀ x y, Q.law (f x) (f y) = P.law x y := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let r (n : ℕ) := (1/2:ℝ)^n
  have ht : Tendsto r l (𝓝 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).mono_left hl
  choose u hu using fun (x : Y) (n : ℕ) => hd.exists_dist_lt x (show 0 < r n by unfold r; positivity)
  have he (x : Y) : Tendsto (fun n => f (u x n)) l (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_comm]
    exact (hu x n).trans hn
  choose Q hQ htest using fun x y => P.along hf hd (he x) (he y)
  have hr (x y : Y) (s : ℝ) : (Q x y).test true s = (Q y x).test false s :=
    tendsto_nhds_unique (htest x y true s)
      ((htest y x false s).congr' (.of_forall fun _ => (P.reverse _ _ _).symm))
  have htri (x y z : Y) (s t : ℝ) :
      (Q x z).test false (s+t) ≤ (Q x y).test false s + (Q y z).test false t :=
    le_of_tendsto_of_tendsto' (htest x z false (s+t))
      ((htest x y false s).add (htest y z false t)) (fun _ => P.triangle _ _ _ s t)
  refine ⟨⟨Q,hQ,hr,htri⟩,fun x y => Law.ext_test fun s => ?_⟩
  have hc := le_of_tendsto_of_tendsto' ((htest (f x) (f y) false s).sub_const ((P.law x y).test false s)).abs
    (ht.add ht) (fun n => (P.compare _ _ x y s).trans (by
      rw [← hf.dist_eq,← hf.dist_eq,dist_comm _ (f x),dist_comm _ (f y)]
      exact add_le_add (hu (f x) n).le (hu (f y) n).le))
  rw [zero_add] at hc
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hc)

end RelativeLaws

end
end ZilberPink.Transport

/-! ## Uniqueness and continuity -/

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
