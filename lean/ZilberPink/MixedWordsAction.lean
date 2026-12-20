import ZilberPink.MixedWordsPair

/-!
# The commutator test is independent of which meridians swap the blocks
-/

namespace ZilberPink.Fuchsian.MixedWords.PairAction

open Coordinates Set
noncomputable section

variable {G : Type*} [Group G] {r : ℕ} {ρ : G →* Mat r}
  (D : PairAction ρ) {a b : G}

private theorem swaps (h : Subgroup.closure ({a,b} : Set G) = ⊤) (ha : a ∉ D.S) (hb : b ∉ D.S)
    (hu : Spectral (ρ a)) (hv : Spectral (ρ b)) (hw : Spectral (ρ (a*b)))
    (hc : Known ρ (circuit a b)) (g : G) : IsAlgebraic ℚ (ρ g).trace :=
  D.swapping h ha hb (known_of_spectral ρ (spectral_inv ρ (spectral_twice ρ hu)))
    (known_of_spectral ρ (spectral_twice ρ hv)) (known_of_spectral ρ hw) hc g

include D in
theorem algebraic (h : Subgroup.closure ({a,b} : Set G) = ⊤)
    (hu : Spectral (ρ a)) (hv : Spectral (ρ b)) (hw : Spectral (ρ (a*b)))
    (hc : Known ρ (circuit a b)) (g : G) : IsAlgebraic ℚ (ρ g).trace := by
  let d := (a*b)⁻¹
  have hd : Spectral (ρ d) := spectral_inv ρ hw
  have hl : b*d = a⁻¹ := by unfold d;group
  have hr : d*a = b⁻¹ := by unfold d;group
  have hy : Subgroup.closure ({b,d} : Set G) = ⊤ := rotate h
  have hk : Known ρ (circuit b d) := hc.cyclic
  by_cases ha : a ∈ D.S <;> by_cases hb : b ∈ D.S
  · exact D.fixed h ha hb (known_of_spectral ρ hu) (known_of_spectral ρ hv) (known_of_spectral ρ hw) g
  · have hn : d ∉ D.S := fun he => hb (D.S.inv_mem_iff.mp (hr ▸ D.S.mul_mem he ha))
    exact D.swaps hy hb hn hv hd (hl.symm ▸ spectral_inv ρ hu) hk g
  · have hn : d ∉ D.S := fun he => ha (D.S.inv_mem_iff.mp (hl ▸ D.S.mul_mem hb he))
    have hz := rotate hy
    have hi := hk.cyclic
    rw [hl,inv_inv] at hz hi
    exact D.swaps hz hn ha hd hu (hr.symm ▸ spectral_inv ρ hv) hi g
  exact D.swaps h ha hb hu hv hw hc g

end
end ZilberPink.Fuchsian.MixedWords.PairAction
