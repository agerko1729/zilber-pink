import ZilberPink.RelativeLawsDense

/-!
# Extension of directed distance laws across any dense isometry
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
