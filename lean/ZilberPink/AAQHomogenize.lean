import ZilberPink.ZLCut

/-!
# Height of a test after homogenization

Each new coefficient is a sum of at most degree plus one
old coefficients. The number field is unchanged.
-/

namespace ZilberPink.Precision

open MvPolynomial

variable {n : ℕ} {K : Type} [Field K] [NumberField K]

private theorem height_sum_range (v : ℕ → K) {h : ℕ} (hv : ∀ d, HeightLE (v d) h) (m : ℕ) :
    HeightLE (∑ d ∈ Finset.range m, v d) (m*(h+1)) := by
  induction m with
  | zero => simpa using (HeightLE.zero (K := K) 0)
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul, ← add_assoc]
    exact ih.add (hv m)

private theorem pad_height (j : Fin n) (P : MvPolynomial (Fin n) K) {k : ℕ}
    (h : ∀ e, HeightLE (P.coeff e) k) (d l : ℕ) (e : Fin n →₀ ℕ) :
    HeightLE ((homogeneousComponent d P * X j ^ l).coeff e) k := by
  classical
  rw [X_pow_eq_monomial, coeff_mul_monomial', mul_one, coeff_homogeneousComponent]
  split_ifs
  · exact h _
  · exact HeightLE.zero _
  · exact HeightLE.zero _

theorem exists_homogeneous_test (j : Fin n) {k : ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hp : p ∈ tests (Fin n) k) :
    ∃ q ∈ tests (Fin n) ((k+1)^2), ∃ d ≤ k, q.IsHomogeneous d ∧
      ∀ t : Fin n → ℂ, t j = 1 → eval t q = eval t p := by
  obtain ⟨K,hK,hF,σ,P,hD,hd,hh,rfl⟩ := hp
  letI := hK
  letI := hF
  let R := Finset.range (P.totalDegree + 1)
  let V := fun i => homogeneousComponent i P * X j ^ (P.totalDegree - i)
  let Q := ∑ i ∈ R, V i
  have hQ : Q.IsHomogeneous P.totalDegree := by
    refine IsHomogeneous.sum R V _ fun i hi => ?_
    have he := (homogeneousComponent_isHomogeneous i P).mul (isHomogeneous_X_pow j (P.totalDegree - i))
    rwa [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at he
  have hk : k ≤ (k+1)^2 := by nlinarith
  refine ⟨map σ Q,⟨K,hK,hF,σ,Q,hD.trans hk,hQ.totalDegree_le.trans (hd.trans hk),?_,rfl⟩,
    P.totalDegree,hd,hQ.map σ,fun t ht => ?_⟩
  · intro e
    have h := height_sum_range (fun i => (V i).coeff e)
      (fun i => pad_height j P hh i (P.totalDegree-i) e) (P.totalDegree+1)
    change HeightLE (Q.coeff e) _
    unfold Q
    rw [coeff_sum]
    exact h.mono (by rw [pow_two]; gcongr)
  change eval t (map σ (∑ i ∈ R, V i)) = _
  simp only [map_sum,V,map_mul,map_pow,map_X,eval_X,ht,one_pow,mul_one]
  rw [← map_sum,← map_sum,sum_homogeneousComponent]

end ZilberPink.Precision
