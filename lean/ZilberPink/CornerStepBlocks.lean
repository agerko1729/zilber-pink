import ZilberPink.TowerBasisIntegral

/-! # Coordinate subspaces and their dimensions -/

namespace ZilberPink.Coordinates.JointCusp.Corner

open Module Set Filtered

variable {r : ℕ} (b : Basis (Fin r) ℂ (Vec r)) (S : Finset (Fin r))

noncomputable def block := Submodule.span ℂ (Set.range (fun i : S => b i))

theorem mem_block (v : Vec r) : v ∈ block b S ↔ ∀ i ∉ S, b.coord i v = 0 := by
  have he : Set.range (fun i : S => b i) = b '' (S:Set (Fin r)) := by ext; simp
  rw [block,he,b.mem_span_image]
  exact ⟨fun h i hi => Finsupp.notMem_support_iff.mp (fun ht => hi (h ht)),
    fun h i hi => by by_contra ht;exact Finsupp.mem_support_iff.mp hi (h i ht)⟩

theorem column_block {i : Fin r} (hi : i ∈ S) : b i ∈ block b S := Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

theorem block_rank : finrank ℂ (block b S) = S.card := by
  have h : LinearIndependent ℂ (fun i : S => b i) := b.linearIndependent.comp _ Subtype.val_injective
  rw [block,finrank_span_eq_card h,Fintype.card_coe]

theorem block_inter {W : ℤ → Submodule ℂ (Vec r)} {m : Fin r → ℤ}
    (h : AdaptedBasis b W m) (j : ℤ) : block b S ⊓ W j = block b (S.filter fun i => m i ≤ j) := by
  ext v
  simp only [Submodule.mem_inf,mem_block,h j v,Finset.mem_filter,not_and_or,not_le]
  exact ⟨fun h i hi => hi.elim (h.1 i) (h.2 i),fun h => ⟨fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi)⟩⟩

end ZilberPink.Coordinates.JointCusp.Corner
