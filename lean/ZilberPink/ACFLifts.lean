import ZilberPink.ACFBands

/-!
# Lifting generators of a stable reduction

Each translated summand admits generators congruent
to the original ones up to the last stable digit.
For positive depth this follows by Nakayama's lemma.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

variable {E : Type} [AddCommGroup E] [Module R E]

private theorem le_of_congruent [Module.Finite R E] {D N : Submodule R E} (hs : saturation N ≤ N)
    (hD : D ≤ N) {l : ℕ} (hl : 0 < l) (he : N ≤ thick D l) : N ≤ D := by
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian N) (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  intro x hx
  obtain ⟨v,hv,_,⟨y,rfl⟩,hy⟩ := Submodule.mem_sup.mp (he hx)
  change v + (2:R)^l • y = x at hy
  have h₁ : y ∈ N := hs ⟨(2:R)^l,pow_ne_zero _ two_ne_zero,by
    rw [show (2:R)^l • y = x - v by rw [← hy]; abel]
    exact N.sub_mem hx (hD hv)⟩
  have h₂ : (2:R)^l ∈ IsLocalRing.maximalIdeal R := by
    rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
    exact dvd_pow_self _ hl.ne'
  rw [← hy]
  exact Submodule.add_mem_sup hv (Submodule.smul_mem_smul h₂ h₁)

def lifted {q : ℕ} (B : Fin q → E) (l : ℕ) (c : Fin q → E) : Submodule R E :=
  Submodule.span R (Set.range (fun i => B i + (2:R)^l • c i))

theorem exists_lifted [Module.Finite R E] {Γ : Type} [Group Γ] (A : Action Γ E) (g : Γ)
    {q : ℕ} (B : Fin q → E) {D : Submodule R E} (hb : Submodule.span R (Set.range B) = D)
    (hs : saturation D ≤ D) {l : ℕ} (hl : A.Stable (thick D l)) :
    ∃ c : Fin q → E, lifted B l c = moved A g D := by
  rcases l.eq_zero_or_pos with rfl | hl'
  · refine ⟨fun i => A.ρ g (B i) - B i,?_⟩
    unfold lifted moved
    rw [← hb,Submodule.map_span,← Set.range_comp]
    simp only [pow_zero,one_smul,add_sub_cancel]
    rfl
  let N := moved A g D
  have he : thick N l = thick D l := (moved_thick A g D l).symm.trans (moved_eq A g _ hl)
  have hv (i : Fin q) : ∃ x : E, B i + (2:R)^l • x ∈ N := by
    have hi : B i ∈ thick N l := by
      rw [he,← hb]
      exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))
    obtain ⟨v,hv,_,⟨x,rfl⟩,hx⟩ := Submodule.mem_sup.mp hi
    change v + (2:R)^l • x = B i at hx
    refine ⟨-x,?_⟩
    rwa [← hx,smul_neg,add_neg_cancel_right]
  choose c hc using hv
  have h₁ : lifted B l c ≤ N := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hc i)
  have h₂ : D ≤ thick (lifted B l c) l := by
    rw [← hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi : B i + (2:R)^l • c i ∈ lifted B l c := Submodule.subset_span ⟨i,rfl⟩
    rw [← add_sub_cancel_right (B i) ((2:R)^l • c i)]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hi) (Submodule.mem_sup_right ⟨c i,rfl⟩)
  refine ⟨c,le_antisymm h₁ (le_of_congruent (moved_saturated A g D hs) h₁ hl' ?_)⟩
  exact (show N ≤ thick N l from le_sup_left).trans (he.le.trans (sup_le h₂ le_sup_right))

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
