import ZilberPink.ZKRoots
import ZilberPink.ZCModel

/-!
# From integral matrix power bounds to quasi-unipotence
-/

namespace ZilberPink.Energy.Hermitian

open Polynomial Matrix

private theorem common_power (s : Multiset ℂ) (h : ∀ z ∈ s, ∃ m : ℕ, 0 < m ∧ z ^ m = 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ z ∈ s, z ^ m = 1 := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | cons z s ih =>
    obtain ⟨m, hm, hz⟩ := h z (Multiset.mem_cons_self ..)
    obtain ⟨n, hn, hs⟩ := ih fun a ha => h a (Multiset.mem_cons_of_mem ha)
    refine ⟨m*n, mul_pos hm hn, fun a ha => ?_⟩
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · rw [pow_mul, hz, one_pow]
    rw [mul_comm, pow_mul, hs a ha, one_pow]

private theorem divides_power (s : Multiset ℂ) {m : ℕ} (h : ∀ z ∈ s, z ^ m = 1) :
    (s.map (X - C ·)).prod ∣ (X ^ m - 1 : Polynomial ℂ) ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hd : X - C z ∣ X ^ m - 1 := dvd_iff_isRoot.mpr (by
      simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_one, h z (Multiset.mem_cons_self ..), sub_self])
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul hd (ih fun a ha => h a (Multiset.mem_cons_of_mem ha))

variable {r : ℕ} {A : Mat r}

theorem PolynomialGrowth.quasiUnipotent (h : PolynomialGrowth A) (ha : IsUnit A)
    (J : Matrix (Fin r) (Fin r) ℤ) (hj : J.map (algebraMap ℤ ℂ) = A) :
    ∃ m : ℕ, 0 < m ∧ (A ^ m - 1) ^ r = 0 := by
  obtain ⟨m, hm, hz⟩ := common_power A.charpoly.roots fun _ hx =>
    h.root_power ha J hj (isRoot_of_mem_roots hx)
  have hs := IsAlgClosed.splits A.charpoly
  have hd := divides_power _ hz
  rw [← hs.eq_prod_roots_of_monic A.charpoly_monic, ← hs.natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hd
  obtain ⟨q, hq⟩ := hd
  have he := congrArg (aeval A) hq
  refine ⟨m, hm, ?_⟩
  simpa only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X, Matrix.aeval_self_charpoly,
    zero_mul] using he

theorem PolynomialGrowth.peripheral (h : PolynomialGrowth A) (ha : IsUnit A)
    (J : Matrix (Fin r) (Fin r) ℤ) (hj : J.map (algebraMap ℤ ℂ) = A) : Nonempty (Peripheral A) := by
  obtain ⟨m, hm, he⟩ := h.quasiUnipotent ha J hj
  exact ⟨⟨ha, m, hm, r+1, Nat.succ_pos _, by rw [pow_succ, he, zero_mul]⟩⟩

end ZilberPink.Energy.Hermitian
