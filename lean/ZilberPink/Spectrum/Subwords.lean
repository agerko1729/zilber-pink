import ZilberPink.Spectrum.Labels

/-!
# Tests on short subwords

Expand by a fixed number of restrictions per active position.
The dyadic precision and the error budget are measured against
the full length, even when there are no active positions.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {A B : Raw ι K}

/-- A comparison of m copies with scalar and error bounds for length n. -/
def Subword (A B : Raw ι K) (n m w d e : ℕ) (F : Finset (𝓞 K))
    (s : List (List (Fin m))) (limit : ℝ) : Prop :=
  ∃ (r : ℕ) (a : Fin r → K) (L : Fin r → Maps A B m), (r:ℝ) ≤ limit ∧
    (∀ j, DyadicBound e n (a j)) ∧ (∀ j, Factors s d F (L j)) ∧
    ∀ x, Accurate w n ((A.power m).val x - output a L x)

private theorem sum_table {m D : ℕ} {c : ℕ → ℕ} (P : Blocks m) (M : Table A B c)
    (h : ∀ j x, (D:K) * (A.power (P.length j)).val x =
      ∑ k, response (M (P.length j) k) x) (x : (A.power m).Index) :
    (∑ t : (∀ j, Fin (c (P.length j))), response (assemble P (fun j => M _ (t j))) x) =
      (D:K)^P.q * (A.power m).val x := by
  simp only [response_assemble]
  let g (j : Fin P.q) (k : Fin (c (P.length j))) :=
    response (M (P.length j) k) (fun i t => x i (P.pos ⟨j, t⟩))
  change (∑ t : (∀ j, Fin (c (P.length j))), ∏ j, g j (t j)) = _
  rw [← Fintype.prod_sum]
  simp only [g, ← h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  congr 1
  change _ = ∏ i, A.val (fun j => x j i)
  rw [← P.pos.prod_comp, Fintype.prod_sigma]
  rfl

variable [NumberField K] [Nonempty ι]

theorem short_subword {R : ℕ} (h : Tensor.ofRaw A ≤ (R : Tensor ι K) * Tensor.ofRaw B)
    (w b : ℕ) : ∃ (d e : ℕ) (F : Finset (𝓞 K)), ∀ n m, m ≤ n →
    ∀ s, Partition s → (∀ t ∈ s, t.length ≤ b) → Subword A B n m w d e F s (R^m) := by
  let d := 3*(b+1)
  have hg (l : ℕ) : (A.power l).Restr ((diagonal (R^l)).times (B.power l)) := by
    apply Tensor.restricts.mp
    rw [Tensor.times, Tensor.diagonal, Tensor.power, Tensor.power, Nat.cast_pow, ← mul_pow]
    exact Tensor.bounded.pow h l
  obtain ⟨D, M, hD, hM⟩ := block_table A B 0 d (fun l => R^l) (fun l _ _ => hg l)
  obtain ⟨F, hF⟩ := table_entries M d
  obtain ⟨e, he⟩ := scalar_round A hD w
  refine ⟨d, e, F, fun n m hmn s hs hb => ?_⟩
  obtain ⟨P, hP, hl⟩ := Blocks.bounded b s hs hb
  obtain ⟨j, hj, hx⟩ := he hmn (P.count_le.trans hmn)
  let I := ∀ t, Fin (R ^ P.length t)
  have hq : ∑ t, P.length t = m := by
    simpa [Fintype.card_sigma] using Fintype.card_congr P.pos
  have hc : (Fintype.card I : ℝ) ≤ R^m := by
    simp [I, Fintype.card_pi, Finset.prod_pow_eq_pow_sum, hq]
  let L (v : I) (t : Fin P.q) := M (P.length t) (v t)
  let a := (j:K) / 2^(e*n)
  refine blocked_test (fun _ : I => a) (fun v => assemble P (L v)) hc
    (fun _ => dyadic_nat e n j hj) (fun v => ?_) (fun x => ?_)
  · exact ⟨P, hP, hl, L v, fun t i x y => hF _ (hl _) _ i x y, rfl⟩
  rw [← Finset.mul_sum, show ∑ v : I, response (assemble P (L v)) x = _ from
    sum_table P M (fun t => hM _ (by omega) (hl t)) x]
  exact ⟨0, fun σ => by simpa only [a, map_zero, mul_zero, sub_zero] using hx σ x⟩

end
end ZilberPink.Spectrum.Raw

/-!
## Uniform precision on subwords of every length

If the ratio of full to active length is large, exact expansion
meets the rate bound. Otherwise the inner precision is increased
by a fixed integral factor.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {A B : Raw ι K}

private theorem Subword.weaken {n n' m w w' d d' e e' : ℕ} {F F' : Finset (𝓞 K)}
    {s : List (List (Fin m))} {u u' : ℝ}
    (h : Subword A B n m w d e F s u) (hw : w'*n' ≤ w*n) (hd : d ≤ d')
    (he : e*n ≤ e'*n') (hF : F ⊆ F') (hu : u ≤ u') : Subword A B n' m w' d' e' F' s u' := by
  obtain ⟨r, a, L, hr, ha, hL, hx⟩ := h
  refine ⟨r, a, L, hr.trans hu, fun j => (ha j).weaken he, fun j => ?_, fun x => (hx x).weaken hw⟩
  obtain ⟨P, hP, hl, M, hM, eq⟩ := hL j
  exact ⟨P, hP, fun i => (hl i).trans hd, M, fun i k x y => hF (hM i k x y), eq⟩

theorem Blocked.subwords [NumberField K] [Nontrivial ι] (h : Blocked A B)
    (u : ℝ) (hu : 1 < u) (w b : ℕ) :
    ∃ (d e N : ℕ) (F : Finset (𝓞 K)), ∀ n ≥ N, ∀ m ≤ n, ∀ s, Partition s →
      (∀ t ∈ s, t.length ≤ b) → Subword A B n m w d e F s (u^n) := by
  classical
  obtain ⟨R, hR⟩ := h.cost
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R:ℝ) hu
  obtain ⟨d, e, F, hs⟩ := short_subword hR w b
  obtain ⟨d', e', N, G, hl⟩ := h u hu (w*k) b
  refine ⟨max d d', max e e', k*N, F ∪ G, fun n hn m hm s hp hsize => ?_⟩
  by_cases hh : k*m ≤ n
  · have hr : (R:ℝ)^m ≤ u^n := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hk.le m).trans ?_
      rw [←pow_mul]
      exact pow_le_pow_right₀ hu.le hh
    exact (hs n m hm s hp hsize).weaken le_rfl (le_max_left _ _)
      (Nat.mul_le_mul_right n (le_max_left _ _)) Finset.subset_union_left hr
  have hN : N ≤ m := by
    by_contra! ht
    exact hh ((Nat.mul_le_mul_left k ht.le).trans hn)
  have hr : w*n ≤ w*k*m := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have hv : Subword A B m m (w*k) d' e' G s (u^m) := hl m hN s hp hsize
  exact hv.weaken hr (le_max_right _ _) (Nat.mul_le_mul (le_max_right _ _) hm)
    Finset.subset_union_right (pow_le_pow_right₀ hu.le hm)

end
end ZilberPink.Spectrum.Raw
