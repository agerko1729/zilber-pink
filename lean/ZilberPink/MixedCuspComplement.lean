import ZilberPink.MixedCuspDefs

/-! # A complement to each Hodge step inside a weight step -/

namespace ZilberPink.MixedFiltrations

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] (D : MixedFiltrations K E)

theorem weight_induction {P : ℤ → Prop} (h₀ : ∀ j, D.W j = ⊥ → P j) (hs : ∀ j, P (j-1) → P j) (j : ℤ) : P j := by
  obtain ⟨b,hb⟩ := D.low
  have h (n : ℕ) : ∀ j ≤ b+n, P j := by
    induction n with
    | zero => exact fun k hk => h₀ k (bot_unique ((D.inc (by omega)).trans_eq hb))
    | succ n ih => exact fun k hk => hs k (ih _ (by omega))
  exact h (j-b).toNat j (by omega)

theorem hodge_induction {P : ℤ → Prop} (h₀ : ∀ p, D.F p = ⊥ → P p) (hs : ∀ p, P (p+1) → P p) (p : ℤ) : P p := by
  obtain ⟨b,hb⟩ := D.last
  have h (n : ℕ) : ∀ p, b ≤ p+n → P p := by
    induction n with
    | zero => exact fun k hk => h₀ k (bot_unique ((D.decF (by omega)).trans_eq hb))
    | succ n ih => exact fun k hk => hs k (ih _ (by omega))
  exact h (b-p).toNat p (by omega)

theorem front_sup_tail (j p : ℤ) : D.front j p ⊔ D.tail j p = D.W j := by
  refine le_antisymm (sup_le inf_le_left (D.tail_le ..)) ?_
  refine D.weight_induction (P := fun j => D.W j ≤ D.front j p ⊔ D.tail j p)
    (fun j hj => hj.trans_le bot_le) (fun j ih => ?_) j
  refine (D.covers j p).trans (sup_le (sup_le le_sup_left ((D.back_le le_rfl _).trans le_sup_right)) (ih.trans ?_))
  exact sup_le_sup (inf_le_inf_right _ (D.inc (by omega))) (D.tail_mono (by omega) _)

theorem front_inf_tail (j p : ℤ) : D.front j p ⊓ D.tail j p = ⊥ := by
  refine D.weight_induction (P := fun j => D.front j p ⊓ D.tail j p = ⊥)
    (fun j hj => by simp [front,hj]) (fun j ih => ?_) j
  apply bot_unique
  rintro x ⟨hx,hy⟩
  have ha : x ∈ D.back j p ⊔ D.W (j-1) := by
    rw [D.tail_eq] at hy
    exact sup_le_sup_left (D.tail_le (j-1) p) (D.back j p) hy
  have hw := D.opposed j p ⟨hx,ha⟩
  rw [← ih]
  exact ⟨⟨hw,hx.2⟩,D.tail_prev hy hw⟩

end ZilberPink.MixedFiltrations
