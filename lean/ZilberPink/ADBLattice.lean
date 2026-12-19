import ZilberPink.ADBWeight

/-!
# Discreteness of the entries of integral maps in Jordan bases

A fixed nonzero scalar clears the denominators at
each pair of basis indices, uniformly in the map.
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open Module

theorem coord_fixed (σ : ℂ ≃+* ℂ) (s : E.D.Index) (u : Vec r) :
    σ (E.D.B.coord s u) = E.D.B.coord s (σ ∘ u) := by
  classical
  have he : σ ∘ u = ∑ i, σ (E.D.B.repr u i) • E.D.B i := by
    funext j
    have ha := congrFun (E.D.B.sum_repr u) j
    change σ (u j) = _
    rw [← ha]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show σ (E.D.B i j) = E.D.B i j from congrFun (E.D.basis_fixed (E.rat σ) i) j]
  rw [he,map_sum]
  simp only [map_smul,Basis.coord_apply,Basis.repr_self_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp

theorem entry_fixed (σ : ℂ ≃+* ℂ) (s : E.Idx F) (A : Mat r) :
    σ (E.entry F s A) = E.entry F s (σ.mapMatrix A) := by
  change σ (F.D.B.coord _ _) = _
  rw [F.coord_fixed]
  have he : σ ∘ A.mulVec (E.D.B s.2) = (σ.mapMatrix A).mulVec (E.D.B s.2) := by
    funext i
    have ht := σ.toRingHom.map_mulVec A (E.D.B s.2) i
    change σ (A.mulVec (E.D.B s.2) i) = (σ.mapMatrix A).mulVec (σ ∘ E.D.B s.2) i at ht
    rwa [E.D.basis_fixed (E.rat σ)] at ht
  rw [he]
  rfl

theorem entry_denominator (s : E.Idx F) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ T : Mat r, FixedSpan.Integral T → ∃ n : ℤ, (n:ℂ) = c * E.entry F s T := by
  classical
  let B : Mat r := fun i j => E.entry F s (single i j 1)
  have hb (i j) : ∃ q : ℚ, (q:ℂ) = B i j := by
    apply rational_of_fixed
    intro σ
    change σ (E.entry F s (single i j 1)) = E.entry F s (single i j 1)
    rw [E.entry_fixed]
    congr 1
    ext u v
    change σ (single i j (1:ℂ) u v) = single i j (1:ℂ) u v
    simp only [single_apply]
    split <;> simp
  obtain ⟨c,hc,he⟩ := FixedSpan.clear hb
  refine ⟨c,hc,fun T ht => ?_⟩
  choose m hm using he
  choose n hn using ht
  refine ⟨∑ i, ∑ j, m i j * n i j,?_⟩
  conv_rhs => rw [matrix_eq_sum_single T]
  simp only [map_sum,Finset.mul_sum,Int.cast_sum,Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hm,hn,show single i j (T i j) = T i j • single i j (1:ℂ) by rw [smul_single,smul_eq_mul,mul_one],
    map_smul,smul_eq_mul,Matrix.smul_apply,smul_eq_mul]
  unfold B
  ring

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
