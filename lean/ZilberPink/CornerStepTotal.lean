import ZilberPink.CornerStepMass

/-! # The total monodromy weight is zero -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Set Module JointCusp.Corner

variable {r : ℕ} {N : Mat r} (D : Chains N)

theorem mass_top : D.mass ⊤ = 0 := by
  classical
  let s := D.weights ∪ D.weights.image Neg.neg
  have hs (j) (hj : j ∈ s) : -j ∈ s := by
    rcases Finset.mem_union.mp hj with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    rw [neg_neg];exact Finset.mem_union_left _ hk
  have he : D.mass ⊤ = -D.mass ⊤ := by
    rw [D.mass_sum (s := s) Finset.subset_union_left,← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ => -j) hs (fun _ _ _ _ h => neg_injective h)
      (fun j hj => ⟨-j,hs _ hj,neg_neg _⟩) fun j _ => ?_
    rw [D.jump_top_neg,neg_mul,neg_neg]
  omega

theorem adapted_sum {b : Basis (Fin r) ℂ (Vec r)} {m : Fin r → ℤ}
    (h : Filtered.AdaptedBasis b D.level m) : ∑ i, m i = 0 := by
  have he : block b Finset.univ = ⊤ := top_unique fun v _ => (mem_block ..).mpr (by simp)
  rw [← D.block_mass h Finset.univ,he,D.mass_top]

end ZilberPink.Coordinates.WeightEstimate.Chains
