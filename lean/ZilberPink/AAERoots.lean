import ZilberPink.AAEFactor
import ZilberPink.NearbyRoots

/-!
# Nearby simultaneous roots, including multiple roots
-/

namespace ZilberPink.Precision.Univariate

open Polynomial Filter
open scoped Topology

variable {T I : Type} [TopologicalSpace T] [Fintype I] {x : T} {S : Set T}
    {B : ℕ} {p : T → I → Polynomial ℂ}

theorem nearby_roots (hd : ∀ y i, (p y i).natDegree ≤ B)
    (hc : ∀ i j, Continuous (fun y => (p y i).coeff j))
    (hr : ∀ k, ∀ᶠ y in 𝓝 x, y ∈ S → (high B (p y) k).rank = (high B (p x) k).rank)
    {z : ℂ} (hz : ∀ i, (p x i).eval z = 0) {U : Set ℂ} (hU : U ∈ 𝓝 z) :
    ∀ᶠ y in 𝓝 x, y ∈ S → ∃ w ∈ U, ∀ i, (p y i).eval w = 0 := by
  classical
  by_cases h : ∃ k, ∃ a ∈ space B (p x), a ≠ 0 ∧ a.natDegree = k
  swap
  · have hm : ∀ a ∈ space B (p x), a ≠ 0 → B+1 ≤ a.natDegree :=
      fun a ha hn => (h ⟨_,a,ha,hn,rfl⟩).elim
    filter_upwards [persists hd hr hm] with y hy hs
    refine ⟨z,mem_of_mem_nhds hU,fun i => ?_⟩
    have he : p y i = 0 := by
      by_contra hn
      exact (hd y i).not_gt (hy hs _ (input_mem _ _ i) hn)
    rw [he,eval_zero]
  obtain ⟨a,ha,hn,he⟩ := Nat.find_spec h
  have hm : ∀ b ∈ space B (p x), b ≠ 0 → a.natDegree ≤ b.natDegree :=
    fun b hb hn => he.le.trans (Nat.find_min' h ⟨b,hb,hn,rfl⟩)
  have hzero : a.eval z = 0 := by
    have hi : Ideal.span (Set.range (p x)) ≤ RingHom.ker (evalRingHom z) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hz i
    exact hi (mem_ideal B _ ha)
  obtain ⟨q,hq,hd',hc',hv⟩ := continuous_divisor hd hc hr ha hn hm
  have hs : ContinuousAt (fun y => (q y).eval z) x := by
    have he' (y) := eval_eq_sum_range' (Nat.lt_succ_of_le (hd' y)) z
    simp_rw [he']
    exact tendsto_finsetSum _ fun i _ => (hc' i).mul_const _
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  have ht : ‖(q x).eval z‖ < ‖(q x).coeff a.natDegree‖ * ε^a.natDegree := by
    rw [hq,hzero,norm_zero,coeff_natDegree]
    exact mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hn)) (pow_pos hε _)
  filter_upwards [hv,hs.norm.eventually_lt ((hc' _).norm.mul_const _) ht] with y hv hh hy
  obtain ⟨hd,hdiv⟩ := hv hy
  rw [← hd,coeff_natDegree] at hh
  obtain ⟨w,hw,hroot⟩ := Specialization.exists_root_of_small_value (q y) z hε.le hh
  refine ⟨w,hball hw,fun i => ?_⟩
  obtain ⟨b,hb⟩ := hdiv i
  rw [hb,eval_mul,hroot,zero_mul]

end ZilberPink.Precision.Univariate
