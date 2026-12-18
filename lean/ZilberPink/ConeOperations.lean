import ZilberPink.ProjectiveAnalyticCone

/-!
# Union and hypersurfaces of algebraic cones
-/

namespace ZilberPink.Coordinates

open MvPolynomial Set

namespace AlgebraicCone

variable {n : ℕ} {S T : Set (Vec n)}

theorem univ : AlgebraicCone (Set.univ : Set (Vec n)) := by
  exact ⟨⟨∅, by ext; simp⟩, fun _ _ _ _ => mem_univ _⟩

theorem empty : AlgebraicCone (∅ : Set (Vec n)) := by
  exact ⟨⟨{1}, by ext; simp⟩, fun _ h => h.elim⟩

theorem origin : AlgebraicCone ({0} : Set (Vec n)) := by
  refine ⟨⟨range X, ?_⟩, fun x hx c _ => by simp [mem_singleton_iff.mp hx]⟩
  ext x
  simp [funext_iff]

theorem hypersurface {p : MvPolynomial (Fin n) ℂ} {N : ℕ}
    (h : ∀ y (a : ℂ), a ≠ 0 → eval (a • y) p = a ^ N * eval y p) :
    AlgebraicCone {y | eval y p = 0} := by
  refine ⟨⟨{p}, by ext; simp⟩, fun x hx c hc => ?_⟩
  exact (h x c hc).trans (by rw [hx, mul_zero])

theorem union (hs : AlgebraicCone S) (ht : AlgebraicCone T) : AlgebraicCone (S ∪ T) := by
  refine ⟨?_, fun x hx c hc => hx.imp (fun h => hs.2 x h c hc) (fun h => ht.2 x h c hc)⟩
  obtain ⟨P, rfl⟩ := hs.1
  obtain ⟨Q, rfl⟩ := ht.1
  refine ⟨{r | ∃ p ∈ P, ∃ q ∈ Q, p * q = r}, ?_⟩
  ext x
  constructor
  · rintro h _ ⟨p, hp, q, hq, rfl⟩
    rw [map_mul, mul_eq_zero]
    exact h.imp (fun h => h p hp) (fun h => h q hq)
  · intro h
    by_cases hp : ∀ p ∈ P, eval x p = 0
    · exact Or.inl hp
    push Not at hp
    obtain ⟨p, hp, hn⟩ := hp
    right
    intro q hq
    have hz := h _ ⟨p, hp, q, hq, rfl⟩
    rw [map_mul, mul_eq_zero] at hz
    exact hz.resolve_left hn

/-- The definition of an analytic cone requires the vertex. -/
theorem analyticCone (h : AlgebraicCone T) (h₀ : 0 ∈ T) : AnalyticCone T := by
  refine ⟨h₀, fun x hx c => ?_, fun x _ => h.zerosAt x⟩
  by_cases hn : c = 0
  · rwa [hn, zero_smul]
  exact h.2 x hx c hn

end AlgebraicCone

theorem AnalyticCone.inter {n : ℕ} {S T : Set (Vec n)} (hs : AnalyticCone S) (ht : AnalyticCone T) :
    AnalyticCone (S ∩ T) :=
  ⟨⟨hs.zero_mem, ht.zero_mem⟩, fun x hx c => ⟨hs.smul_mem x hx.1 c, ht.smul_mem x hx.2 c⟩,
    fun x hx => (hs.equations x hx).inter (ht.equations x hx)⟩

theorem AnalyticCone.algebraic_of_rank_zero {S : Set (Vec 0)} (h : AnalyticCone S) :
    AlgebraicCone S := by
  have he : S = Set.univ := eq_univ_of_forall fun x => (Subsingleton.elim 0 x) ▸ h.zero_mem
  rw [he]
  exact AlgebraicCone.univ

theorem AnalyticCone.algebraic_of_rank_one {S : Set (Vec 1)} (h : AnalyticCone S) :
    AlgebraicCone S := by
  by_cases hn : ∃ x ∈ S, x 0 ≠ 0
  · obtain ⟨x, hx, hx₀⟩ := hn
    have he : S = Set.univ := eq_univ_of_forall fun y => by
      have hy : (y 0 / x 0) • x = y := by
        funext i
        rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hx₀]
      rw [← hy]
      exact h.smul_mem x hx _
    rw [he]
    exact AlgebraicCone.univ
  push Not at hn
  have he : S = {0} := by
    refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.mpr h.zero_mem)
    exact funext fun i => by rw [Subsingleton.elim i 0, hn x hx]; rfl
  rw [he]
  exact AlgebraicCone.origin

end ZilberPink.Coordinates
