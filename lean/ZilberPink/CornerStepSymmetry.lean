import ZilberPink.CornerStepJump

/-!
# Symmetry for a second monodromy filtration

When a nilpotent acts as a morphism of degree (-1,-1) on
some mixed filtration, its own centered monodromy weight
filtration has symmetric Hodge jumps.
-/

namespace ZilberPink.MixedFiltrations.Morphism

open Set Matrix Module Coordinates Coordinates.WeightEstimate
noncomputable section

variable {r : ℕ} {N : Mat r} {M : MixedFiltrations ℂ (Vec r)}
    (h : M.Morphism M N.mulVecLin (-2) (-1)) (D : Chains N)
include h

theorem part_dim (A : Set (ℤ × ℤ)) (j : ℤ) :
    finrank ℂ ↥(M.part A ⊓ D.level j) + finrank ℂ ↥((M.cut A).ker ⊓ D.level j) = finrank ℂ (D.level j) := by
  have he : (D.level j).map (M.cut A) = M.part A ⊓ D.level j := by
    apply le_antisymm
    · rintro x ⟨v,hv,rfl⟩
      exact ⟨M.cut_mem _ _,h.cut_level A D j hv⟩
    exact fun _ hv => ⟨_,hv.2,M.cut_id hv.1⟩
  rw [← he,inf_comm (M.cut A).ker]
  exact Filtered.map_add_kernel _ _

theorem part_jump (A : Set (ℤ × ℤ)) (j : ℤ) :
    D.jump (M.part A) j + D.jump (M.cut A).ker j = D.jump ⊤ j := by
  have hl := h.part_dim D A j
  have hu := h.part_dim D A (j-1)
  unfold Chains.jump
  rw [top_inf_eq,top_inf_eq,← hl,← hu,Nat.cast_add,Nat.cast_add]
  abel

theorem jump_shift (p : ℤ) (m : ℕ) : D.jump (M.F p) m = D.jump (M.F (p-m)) (-(m:ℤ)) := by
  rw [M.F_eq,M.F_eq]
  let A := {i : ℤ × ℤ | p ≤ i.2}
  let B := {i : ℤ × ℤ | p-m ≤ i.2}
  have he (x) : (N^m).mulVec (M.cut A x) = M.cut B ((N^m).mulVec x) :=
    LinearMap.congr_fun ((h.power m).cut (U := A) (S := B) fun _ q => by change p ≤ q ↔ p-m ≤ q+(m:ℤ)*(-1);omega) x
  have ha : MapsTo (N^m).mulVec (M.part A) (M.part B) := by
    intro x hx
    rw [← M.cut_id hx,he]
    exact M.cut_mem _ _
  have hb : MapsTo (N^m).mulVec (M.cut A).ker (M.cut B).ker := by
    intro x hx
    change M.cut B ((N^m).mulVec x) = 0
    rw [← he,show M.cut A x = 0 from hx,mulVec_zero]
  have h₁ := D.powers_jump m ha
  have h₂ := D.powers_jump m hb
  have h₃ := h.part_jump D A m
  have h₄ := h.part_jump D B (-(m:ℤ))
  rw [D.jump_top_neg] at h₄
  change D.jump (M.part A) m = D.jump (M.part B) (-(m:ℤ))
  omega

end
end ZilberPink.MixedFiltrations.Morphism
