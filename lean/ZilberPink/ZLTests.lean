import ZilberPink.ZLClear

/-!
# A uniform budget for every test in a varying finite list
-/

namespace ZilberPink.Precision

open Filter MvPolynomial
variable {I : Type} {l : Filter ℕ} {u : ℕ → ℕ}

theorem exists_test_iff (p : MvPolynomial I ℂ) :
    (∃ b : ℕ, p ∈ tests I b) ↔ ∀ e, IsAlgebraic ℚ (p.coeff e) := by
  classical
  constructor
  · rintro ⟨_,K,hK,hF,σ,q,_,_,_,rfl⟩
    letI := hK
    letI := hF
    exact Chow.algebraic_numberField_map σ q
  intro hp
  obtain ⟨K,hK,hF,σ,q,he⟩ := Chow.exists_numberField_polynomial hp
  letI := hK
  letI := hF
  have ht : 0 < (Module.finrank ℚ K : ℝ) * Real.log 2 := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    positivity
  obtain ⟨m,hm⟩ := Finite.exists_le (fun e : q.support =>
    Height.logHeight₁ (q.coeff e.val) / ((Module.finrank ℚ K : ℝ) * Real.log 2))
  obtain ⟨k,hk⟩ := exists_nat_ge m
  let B := k + q.totalDegree + Module.finrank ℚ K
  refine ⟨B,K,hK,hF,σ,q,by unfold B; omega,by unfold B; omega,fun e => ?_,he.symm⟩
  by_cases hv : e ∈ q.support
  · rw [mul_assoc]
    exact (div_le_iff₀ ht).mp ((hm ⟨e,hv⟩).trans (hk.trans (Nat.cast_le.mpr (by unfold B; omega))))
  rw [notMem_support_iff.mp hv,Height.logHeight₁_zero]
  positivity

theorem lowHeight_const (hu : Tendsto u l atTop) {p : MvPolynomial I ℂ}
    (hp : ∀ e, IsAlgebraic ℚ (p.coeff e)) : LowHeight l u (fun _ => p) := by
  obtain ⟨b,hb⟩ := (exists_test_iff p).mpr hp
  exact ⟨_,_,_,subpower_const hu b,subpower_const hu b,subpower_const hu b,.of_forall fun _ => hb⟩

theorem lowHeight_zero (hu : Tendsto u l atTop) : LowHeight l u (fun _ => (0 : MvPolynomial I ℂ)) :=
  lowHeight_const hu fun _ => by simp only [coeff_zero]; exact isAlgebraic_zero

theorem lowHeight_one (hu : Tendsto u l atTop) : LowHeight l u (fun _ => (1 : MvPolynomial I ℂ)) := by
  apply lowHeight_const hu
  simpa only [map_one] using Chow.algebraic_numberField_map (algebraMap ℚ ℂ) (1 : MvPolynomial I ℚ)

theorem lowHeight_X (hu : Tendsto u l atTop) (i : I) : LowHeight l u (fun _ => X i) := by
  apply lowHeight_const hu
  simpa only [map_X] using Chow.algebraic_numberField_map (algebraMap ℚ ℂ) (X i)

theorem lowHeight_congr {p q : ℕ → MvPolynomial I ℂ} (hp : LowHeight l u p) (he : p =ᶠ[l] q) :
    LowHeight l u q := by
  obtain ⟨b,hb,h⟩ := hp.exists_budget
  exact ⟨b,b,b,hb,hb,hb,(he.and h).mono fun _ h => h.1 ▸ h.2⟩

noncomputable def testCost (p : MvPolynomial I ℂ) : ℕ :=
  sInf {k : ℕ | p ∈ tests I k}

theorem LowHeightList.exists_budget {E : ℕ → Finset (MvPolynomial I ℂ)} (h : LowHeightList l u E) :
    ∃ b, Subpower l b u ∧ ∀ᶠ a in l, ∀ p ∈ E a, p ∈ tests I (b a) := by
  classical
  have hs (a) : ∃ q, (q ∈ E a ∨ q = 0) ∧ ∀ p ∈ E a, testCost p ≤ testCost q := by
    by_cases he : (E a).Nonempty
    · obtain ⟨q,hq,hm⟩ := Finset.exists_max_image _ testCost he
      exact ⟨q,Or.inl hq,hm⟩
    exact ⟨0,Or.inr rfl,fun p hp => (he ⟨p,hp⟩).elim⟩
  choose q hq hm using hs
  obtain ⟨b,hb,ht⟩ := (h q hq).exists_budget
  have hu := h.eventually_all (P := fun a p => p ∈ tests I (u a)) (fun _ hf _ => hf.eventually_tests)
  refine ⟨b,hb,?_⟩
  filter_upwards [hu,ht] with a ha hq' p hp
  have he : p ∈ tests I (testCost p) := Nat.sInf_mem (show {k : ℕ | p ∈ tests I k}.Nonempty from ⟨u a,ha p hp⟩)
  exact tests_mono I ((hm a p hp).trans (Nat.sInf_le hq')) he

end ZilberPink.Precision
