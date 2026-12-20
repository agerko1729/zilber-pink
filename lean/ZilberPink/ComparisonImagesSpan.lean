import ZilberPink.ComparisonImagesLinear

/-!
# Integral spanning families in rational image spaces

The entry bound grows at most linearly in the source bound.
-/

namespace ZilberPink.Coordinates.IntegralImages

open EndHodge Set
noncomputable section

variable {r s : ℕ}

def BoundedSpan (J : Submodule ℂ (Mat r)) (b : ℕ) : Prop :=
  ∃ (I : Type) (T : I → SquareZ r), Submodule.span ℂ (range (fun i => lift (T i))) = J ∧
    ∀ i j k, ‖(T i j k : ℂ)‖ ≤ b

theorem BoundedSpan.mono {J : Submodule ℂ (Mat r)} {a b : ℕ} (h : BoundedSpan J a) (he : a ≤ b) :
    BoundedSpan J b := by
  obtain ⟨I,T,ht,h⟩ := h
  exact ⟨I,T,ht,fun i j k => (h i j k).trans (Nat.cast_le.mpr he)⟩

theorem applyZ_bound {m : ℕ} (F : Fin m → Coeff r s ℤ) :
    ∃ C : ℕ, ∀ (A : SquareZ r) {H : ℕ}, (∀ i j, ‖(A i j : ℂ)‖ ≤ H) →
      ∀ i j k, ‖(applyZ (F i) A j k : ℂ)‖ ≤ ↑(C*H) := by
  obtain ⟨d,hd⟩ := Finite.exists_le (fun p : Fin m × Fin (s*s) => ∑ l, ‖(F p.1 p.2 l : ℂ)‖)
  obtain ⟨C,hC⟩ := exists_nat_ge d
  refine ⟨C,fun A {H} h i j k => ?_⟩
  let q := Segre.index j k
  change ‖lift (applyZ (F i) A) j k‖ ≤ _
  rw [← evaluate_lift]
  change ‖∑ l, (F i q l : ℂ) * ((pack A l : ℤ) : ℂ)‖ ≤ _
  rw [Nat.cast_mul]
  apply le_trans (norm_sum_le _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((hd (i,q)).trans hC) (Nat.cast_nonneg _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _)

theorem boundedSpan_map (L : Mat r →ₗ[ℂ] Mat s) :
    ∃ C : ℕ, ∀ (J : Submodule ℂ (Mat r)) {b : ℕ}, BoundedSpan J b → Stable (J.map L) →
      BoundedSpan (J.map L) (C*b) := by
  obtain ⟨k,F,hF⟩ := exists_integral_maps L
  obtain ⟨C,hC⟩ := applyZ_bound F
  refine ⟨C,?_⟩
  rintro J b ⟨I,T,ht,hb⟩ hJ
  let B := fun u : Fin k × I => applyZ (F u.1) (T u.2)
  let W := Submodule.span ℂ (range (fun u => lift (B u)))
  refine ⟨Fin k × I,B,le_antisymm ?_ ?_,fun u => hC _ (hb u.2) u.1⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    apply (hF (T j) _).1 hJ _ i
    refine ⟨lift (T j),?_,rfl⟩
    rw [← ht]
    exact Submodule.subset_span (mem_range_self j)
  change J.map L ≤ W
  rw [Submodule.map_le_iff_le_comap,← ht,Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  exact (hF (T j) W).2 fun i => Submodule.subset_span ⟨(i,j),rfl⟩

end
end ZilberPink.Coordinates.IntegralImages
