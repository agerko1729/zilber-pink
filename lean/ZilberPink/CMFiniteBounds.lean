import ZilberPink.CMOrbitBounds

/-!
# Combining finitely many bounds for joint conjugates
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

/-- An upper estimate for the first invariant in terms of the
second discriminant. Both parameters are required to be exceptional. -/
def Controls (P : ℂ → ℂ → Prop) : Prop := ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
  ∀ x ∈ exceptional, ∀ y ∈ exceptional, P x y → ‖jInvariant x‖ ≤ C * (discIndex y : ℝ)^k

namespace Controls

theorem mono {P R : ℂ → ℂ → Prop} (h : Controls P) (hr : ∀ x y, R x y → P x y) : Controls R := by
  obtain ⟨C,k,hC,hb⟩ := h
  exact ⟨C,k,hC,fun x hx y hy he => hb x hx y hy (hr x y he)⟩

theorem union {P R : ℂ → ℂ → Prop} (h : Controls P) (g : Controls R) :
    Controls (fun x y => P x y ∨ R x y) := by
  obtain ⟨C,k,hC,hb⟩ := h
  obtain ⟨D,n,hD,hd⟩ := g
  refine ⟨max C D,max k n,hC.trans (le_max_left ..),fun x hx y hy h => ?_⟩
  have hp : (1 : ℝ) ≤ discIndex y := Nat.one_le_cast.mpr (parameterPoints_pos (mem_discIndex hy))
  rcases h with h | h
  · exact (hb x hx y hy h).trans (mul_le_mul (le_max_left ..)
      (pow_le_pow_right₀ hp (le_max_left ..)) (by positivity) (hC.trans (le_max_left ..)))
  exact (hd x hx y hy h).trans (mul_le_mul (le_max_right ..)
    (pow_le_pow_right₀ hp (le_max_right ..)) (by positivity) (hD.trans (le_max_right ..)))

theorem family {T : Type} {U : Set T} (hu : U.Finite) (P : T → ℂ → ℂ → Prop)
    (h : ∀ t ∈ U, Controls (P t)) : Controls (fun x y => ∃ t ∈ U, P t x y) := by
  induction U,hu using Set.Finite.induction_on with
  | empty => exact ⟨0,0,le_rfl,fun _ _ _ _ ⟨_,ht,_⟩ => ht.elim⟩
  | @insert t U _ _ ih =>
    apply ((h t (mem_insert _ _)).union (ih (fun _ ht => h _ (mem_insert_of_mem _ ht)))).mono
    rintro x y ⟨s,rfl | hs,he⟩
    · exact Or.inl he
    exact Or.inr ⟨s,hs,he⟩

theorem finite {P R : ℂ → ℂ → Prop} (h : Controls P) (g : Controls R)
    {S : Set (ℂ × ℂ)} (he : S ⊆ exceptional ×ˢ exceptional)
    (hσ : ∀ z ∈ S, ∀ σ : ℂ ≃+* ℂ, P (σ z.1) (σ z.2) ∧ R (σ z.2) (σ z.1)) : S.Finite := by
  obtain ⟨C,k,hC,hb⟩ := h.union g
  apply finite_of_conjugate_bounds S he C hC k
  intro z hz σ
  obtain ⟨ha,hc⟩ := hσ z hz σ
  have hx := exceptional_stable (he hz).1 σ
  have hy := exceptional_stable (he hz).2 σ
  exact ⟨hb _ hx _ hy (Or.inl ha),hb _ hy _ hx (Or.inr hc)⟩

end Controls
end
end ZilberPink.Legendre
