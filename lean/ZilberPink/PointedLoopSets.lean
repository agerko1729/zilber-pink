import ZilberPink.PointedLoopFunctions
import ZilberPink.QuadraticSliceHeight
import ZilberPink.NorthcottBound

/-!
# Finiteness at fixed budget on punctured planes
-/

namespace ZilberPink.Coordinates.AffineLine

open Set Precision
noncomputable section
variable (r m : ℕ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
  (F : Mat r) (G : Subgroup (RationalChange r)) (k : ℕ)

def movingHeights : Set ℕ :=
  {j | ∃ (P : Finset ℂ) (h₀ : (0:ℂ) ∉ P) (h₁ : (1:ℂ) ∉ P), P.card ≤ m ∧
    (∀ z ∈ P, Locus.ArithmeticCost (fun _ : Fin 1 => z) k k) ∧
    ∃ W ∈ (ClosedFamily.plane P).movingTests r,
    let x := of 0 h₀
    let y := of 1 h₁
    W.label = a ∧ W.Q x = Q ∧ W.H x x = F ∧ W.monodromyGroup x = G ∧
    W.pointOrbitRank y + 2 ≤ W.data.a (whole (Space P)) ∧
    W.intrinsicHeight ((model P).pointsOf (fun _ => y) 0) = j}

private theorem finite_pole_sets :
    {P : Finset ℂ | ∀ z ∈ P, Locus.ArithmeticCost (fun _ : Fin 1 => z) k k}.Finite := by
  let S := {z : ℂ | Locus.ArithmeticCost (fun _ : Fin 1 => z) k k}
  have hS : S.Finite := by
    apply (HeightBox.finite_of_height k (k*k)).subset
    rintro z ⟨J,hJ,_,hm,hd,hh⟩
    letI := hJ
    let v : J := ⟨z,hm 0⟩
    have ht := HeightLE.iff_mulHeight.mp (hh J le_rfl (fun _ => v) rfl 0)
    exact ⟨J,inferInstance,hJ,algebraMap J ℂ,v,hd,
      ht.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left k hd)),rfl⟩
  let f := fun P : Finset ℂ => (P : Set ℂ)
  have hi : Function.Injective f := Finset.coe_injective
  exact (hS.powerset.preimage hi.injOn).subset fun _ h => h

theorem finite_movingHeights : (movingHeights r m a Q F G k).Finite := by
  let S := {P : Finset ℂ | ∀ z ∈ P, Locus.ArithmeticCost (fun _ : Fin 1 => z) k k}
  let T := fun P : Finset ℂ => {j : ℕ | ∃ (h₀ : (0:ℂ) ∉ P) (h₁ : (1:ℂ) ∉ P),
    ∃ W ∈ (ClosedFamily.plane P).fullAtFrame (of 0 h₀) r 0 a Q F,
      (ClosedFamily.plane P).pointHeights W (of 1 h₁) = j}
  have ht (P : Finset ℂ) : (T P).Finite := by
    by_cases h : (T P).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact finite_empty
    obtain ⟨_,h₀,h₁,_⟩ := h
    let A := ClosedFamily.plane P
    apply ((A.finite_pointHeights (of 0 h₀) r 0 a Q F).image (fun g => g (of 1 h₁))).subset
    rintro _ ⟨_,_,W,hW,rfl⟩
    exact ⟨_,⟨W,hW,rfl⟩,rfl⟩
  apply ((show S.Finite from finite_pole_sets k).biUnion (fun P _ => ht P)).subset
  rintro _ ⟨P,h₀,h₁,_,hP,W,hW,ha,hQ,hF,_,_,rfl⟩
  obtain ⟨_,hw,_⟩ := hW.2.2.2.2.2
  exact mem_iUnion₂.mpr ⟨P,hP,h₀,h₁,W,⟨hW.1,hw.at_point _,ha,hQ,hF⟩,rfl⟩

end
end ZilberPink.Coordinates.AffineLine
