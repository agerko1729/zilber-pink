import ZilberPink.IsogenyHeightHermite
import ZilberPink.IntegerKernel

/-!
# A bounded nonzero integral intertwiner

The kernel in four variables has a basis of integral vectors
of polynomially bounded size, independently of the number
of intertwining equations.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
variable {I : Type} (A B : I → MatZ)

def equations : Matrix (I × Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  fun u v => (if u.2.1 = v.1 then A u.1 v.2 u.2.2 else 0) -
    (if u.2.2 = v.2 then B u.1 u.2.1 v.1 else 0)

theorem kernel_iff (T : Mat 2) : (fun v : Fin 2 × Fin 2 => T v.1 v.2) ∈ IntegerKernel.kernel (equations A B) ↔
    ∀ i, T * (A i).map (Int.castRingHom ℂ) = (B i).map (Int.castRingHom ℂ) * T := by
  let f := Int.castRingHom ℂ
  let t := fun v : Fin 2 × Fin 2 => T v.1 v.2
  have he (i s u) : ((equations A B).map f).mulVec t (i,s,u) =
      (T * (A i).map f) s u - ((B i).map f * T) s u := by
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases s <;> fin_cases u <;> simp [t,equations] <;> ring
  change ((equations A B).map f).mulVec t = 0 ↔ _
  constructor
  · intro h i
    ext s u
    exact sub_eq_zero.mp ((he i s u).symm.trans (congrFun h (i,s,u)))
  intro h
  funext v
  obtain ⟨i,s,u⟩ := v
  rw [he,h i,sub_self,Pi.zero_apply]

theorem exists_small_intertwiner {H : ℝ} (hp : 0 ≤ H)
    (ha : ∀ i s t, |(A i s t:ℝ)| ≤ H) (hb : ∀ i s t, |(B i s t:ℝ)| ≤ H)
    {T : Mat 2} (ht : T ≠ 0) (he : ∀ i, T * (A i).map (Int.castRingHom ℂ) = (B i).map (Int.castRingHom ℂ) * T) :
    ∃ U : MatZ, U.map (Int.castRingHom ℂ) ≠ 0 ∧ (∀ i, U * A i = B i * U) ∧
      ∀ i j, |(U i j:ℝ)| ≤ (9*(1+2*H))^81 := by
  let M := equations A B
  have hc (i j) : |(M i j:ℝ)| ≤ 2*H := by
    unfold M equations
    rw [Int.cast_sub,two_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · split <;> first | apply ha | simpa using hp
    · split <;> first | apply hb | simpa using hp
  obtain ⟨q,v,hv,hh⟩ := IntegerKernel.bounded_basis M _ (by positivity) hc
  have hn : Nontrivial (IntegerKernel.kernel M) := by
    refine ⟨⟨⟨_,(kernel_iff A B T).mpr he⟩,0,fun h => ht ?_⟩⟩
    ext i j
    exact congrFun (congrArg Subtype.val h) (i,j)
  letI := hn
  let k : Fin (Module.finrank ℂ (IntegerKernel.kernel M)) := ⟨0,Module.finrank_pos⟩
  let U : MatZ := fun i j => v k (i,j)
  have hU : (q k).val = fun p : Fin 2 × Fin 2 => (U.map (Int.castRingHom ℂ)) p.1 p.2 := funext (hv k)
  refine ⟨U,fun h => q.ne_zero k (Subtype.ext ?_),fun i => ?_,fun i j => ?_⟩
  · rw [hU,h]
    rfl
  · have h := (kernel_iff A B _).mp (hU ▸ (q k).property) i
    rw [← Matrix.map_mul,← Matrix.map_mul] at h
    ext s t
    exact Int.cast_injective (congrFun (congrFun h s) t : ((U * A i) s t:ℂ) = ((B i * U) s t:ℂ))
  have hk := hh k (i,j)
  norm_num only [Fintype.card_prod,Fintype.card_fin,Nat.cast_ofNat] at hk
  exact hk

end
end ZilberPink.Legendre.IsogenyHeight
