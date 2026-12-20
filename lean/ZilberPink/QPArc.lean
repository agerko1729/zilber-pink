import ZilberPink.QPArcBound
import ZilberPink.QPJet

/-!
# Relative separation on an analytic arc

The quantitative hypothesis is a bound on the order and size
of one Taylor coefficient per nontrivial test. This module
does not construct an arc or prove a multiplicity estimate.
-/

namespace ZilberPink.Separation

open Filter Metric MvPolynomial
open scoped Topology

variable {d : ℕ} {S : Set (Fin d → ℂ)} {u : ℂ → Fin d → ℂ}

def TestJetBound (S : Set (Fin d → ℂ)) (u : ℂ → Fin d → ℂ) : Prop :=
  ∃ b : ℕ, ∀ᶠ k in atTop, ∀ p ∈ affineTests d k,
    (∃ x ∈ S, eval x p ≠ 0) → JetBound (fun z => eval (u z) p) (k^b)

private theorem diskCost_le {k c : ℕ} (hk : 17 ≤ k) (hc : 1 ≤ c) :
    diskCost (k^c) k ≤ k^(1+c*2) := by
  let A := k^c
  have hA : k ≤ A := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < k) hc
  have hB : A ≤ A^2 := by nlinarith
  calc
    _ = (A + (2*A+1) + k) * (2*A+1) + A + 1 := rfl
    _ ≤ (5*A) * (3*A) + A^2 + A^2 := by gcongr <;> omega
    _ = 17 * A^2 := by ring
    _ ≤ k * A^2 := Nat.mul_le_mul_right _ hk
    _ = _ := by rw [pow_add, pow_one, pow_mul]

/-- Every neighborhood of the origin contains a parameter whose
image is separated relative to the given affine locus. -/
theorem exists_on_arc (hu : AnalyticOnNhd ℂ u (closedBall 0 1))
    (hs : ∀ᶠ z in 𝓝 0, u z ∈ S) (hj : TestJetBound S u)
    {U : Set ℂ} (hU : U ∈ 𝓝 0) : ∃ z ∈ U, SeparatedOn S (u z) := by
  classical
  obtain ⟨b,hj⟩ := hj
  let c := 10*(2+d)+b+1
  let F := fun k => ((Precision.tests_finite _ _).subset (affineTests_subset d k)).toFinset
  let f := fun (p : MvPolynomial (Fin d) ℂ) z => eval (u z) p
  have hf (p) : DifferentiableOn ℂ (f p) (closedBall 0 1) := fun z hz =>
    (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (hu z hz)) p).differentiableAt.differentiableWithinAt
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hs)
  obtain ⟨z,hz,h⟩ := exists_separated_holomorphic F f (fun k => k^c) hε
  obtain ⟨hzU,hzS⟩ := hball (mem_ball_zero_iff.mpr hz)
  refine ⟨z,hzU,hzS,1+c*2,?_⟩
  filter_upwards [h,hj,affineTests_upper hu,eventually_ge_atTop 17] with k hg hjet hupper hk p hp hn
  have hpow {i : ℕ} (hi : i ≤ c) : k ^ i ≤ k ^ c := Nat.pow_le_pow_right (by omega) hi
  have hN : (F k).card ≤ 2 ^ (k^c) := by
    rw [show (F k).card = (affineTests d k).ncard from (Set.ncard_eq_toFinset_card _ _).symm]
    exact (affineTests_card (by omega)).trans (Nat.pow_le_pow_right (by decide) (hpow (by unfold c; omega)))
  have hB : 6*(k^b)+1 ≤ k^c := calc
    _ ≤ 7*(k^b) := by have ht : 0 < k^b := pow_pos (by omega) _; omega
    _ ≤ k^(b+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := hpow (by unfold c; omega)
  have hd : DiskBounds (f p) (k^c) := DiskBounds.of_jet (hf p)
    (fun x hx => (hupper p hp x hx).trans (pow_le_pow_right₀ (by norm_num) (hpow (by unfold c; omega))))
    (hjet p hp hn) hB
  have he := hg hN p (by simpa [F] using hp) hd
  apply le_trans _ he
  let A := diskCost (k^c) k
  have hA : (A : ℝ) ≤ (k : ℝ)^(1+c*2) := by
    exact_mod_cast diskCost_le hk (by unfold c; omega : 1 ≤ c)
  rw [Real.exp_neg, inv_pow]
  exact inv_anti₀ (by positivity) ((Precision.two_pow_le_exp A).trans (Real.exp_le_exp.mpr hA))

theorem closure_separatedOn_of_arc (hu : AnalyticOnNhd ℂ u (closedBall 0 1))
    (hs : ∀ᶠ z in 𝓝 0, u z ∈ S) (hj : TestJetBound S u) {T : Set (Fin d → ℂ)}
    (hT : ∀ᶠ z in 𝓝 0, u z ∈ T) : u 0 ∈ closure {t ∈ T | SeparatedOn S t} := by
  refine mem_closure_iff_nhds.mpr fun U hU => ?_
  have hc := (hu 0 (mem_closedBall_self (by norm_num))).continuousAt
  obtain ⟨z,⟨hz,ht⟩,he⟩ := exists_on_arc hu hs hj (inter_mem (hc hU) hT)
  exact ⟨u z,hz,ht,he⟩

alias disk_cost_bound := diskCost_le

end ZilberPink.Separation
