import ZilberPink.AAERows
import ZilberPink.AAEKernel

/-!
# A common divisor with continuous coefficients on the base locus
-/

namespace ZilberPink.Precision.Univariate

open Filter Polynomial
open scoped Topology
noncomputable section

variable {T I : Type} [TopologicalSpace T] [Fintype I] {x : T} {S : Set T}
    {B : ℕ} {p : T → I → Polynomial ℂ}
    (hd : ∀ y i, (p y i).natDegree ≤ B)
    (hc : ∀ i j, Continuous (fun y => (p y i).coeff j))
    (hr : ∀ k, ∀ᶠ y in 𝓝 x, y ∈ S → (high B (p y) k).rank = (high B (p x) k).rank)

include hd hr in
theorem persists {k : ℕ} (h : ∀ a ∈ space B (p x), a ≠ 0 → k ≤ a.natDegree) :
    ∀ᶠ y in 𝓝 x, y ∈ S → ∀ a ∈ space B (p y), a ≠ 0 → k ≤ a.natDegree := by
  filter_upwards [hr 0,hr k] with y h₀ hk hy
  rw [degree_bound_iff _ _ (hd y),h₀ hy,hk hy]
  exact (degree_bound_iff _ _ (hd x) _).mp h

include hc in
omit [Fintype I] in
private theorem continuous_column (j : I × Fin (B+1)) (k : ℕ) :
    Continuous (fun y => (column B (p y) j).coeff k) := by
  simp only [column,coeff_X_pow_mul']
  split_ifs
  · exact hc _ _
  exact continuous_const

include hd hc hr in
theorem continuous_divisor {a : Polynomial ℂ} (ha : a ∈ space B (p x)) (hn : a ≠ 0)
    (hm : ∀ b ∈ space B (p x), b ≠ 0 → a.natDegree ≤ b.natDegree) :
    ∃ q : T → Polynomial ℂ, q x = a ∧ (∀ y, (q y).natDegree ≤ 2*B) ∧
      (∀ k, ContinuousAt (fun y => (q y).coeff k) x) ∧
      ∀ᶠ y in 𝓝 x, y ∈ S → (q y).natDegree = a.natDegree ∧ ∀ i, q y ∣ p y i := by
  let k := a.natDegree
  let A := fun y => high B (p y) (k+1)
  have hA : Continuous A := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [A,high]
    split_ifs
    · exact continuous_column hc _ _
    exact continuous_const
  obtain ⟨v,hv⟩ := (mem_space_iff _ _ _).mp ha
  have hzero : (A x).mulVec v = 0 :=
    (high_zero _ _ (hd x) _ _).mpr (Or.inr (by rw [hv]; exact Nat.lt_succ_self _))
  obtain ⟨w,hw,hw₀,hw'⟩ := MinorCorrection.exists_continuous_kernel hA (hr (k+1)) hzero
  let q := fun y => comb B (p y) (w y)
  have he : q x = a := by unfold q; rw [hw₀,hv]
  have hq (i) : ContinuousAt (fun y => (q y).coeff i) x := by
    simp only [q,comb,finsetSum_coeff,coeff_smul,smul_eq_mul]
    exact tendsto_finsetSum _ fun j _ =>
      (continuousAt_pi.mp hw j).mul (continuous_column hc j i).continuousAt
  refine ⟨q,he,fun y => comb_degree _ _ (hd y) _,hq,?_⟩
  have hh : (q x).coeff k ≠ 0 := by rw [he,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn
  filter_upwards [hw',persists hd hr hm,(hq k).eventually_ne hh] with y hy hm hne hS
  have hq' : q y ∈ space B (p y) := (mem_space_iff _ _ _).mpr ⟨w y,rfl⟩
  have hn' : q y ≠ 0 := fun e => hne (by rw [e,coeff_zero])
  have hlt := ((high_zero _ _ (hd y) (k+1) _).mp (hy hS)).resolve_left hn'
  have he' : (q y).natDegree = a.natDegree := le_antisymm (Nat.le_of_lt_succ hlt) (hm hS _ hq' hn')
  refine ⟨he',dvd_of_minimal _ _ (hd y) hq' hn' ?_⟩
  rw [he']
  exact hm hS

end
end ZilberPink.Precision.Univariate
