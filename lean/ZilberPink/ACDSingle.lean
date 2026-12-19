import ZilberPink.ACAWitness
import ZilberPink.PeriodZero

/-! # Original vectors in tensor format (1, 1) -/

namespace ZilberPink.Coordinates.Tensor

open Set

variable {r : ℕ}

def singleIndex (i : Fin r) : Word r 1 1 := fun _ => (fun _ => some i,fun _ => none)

theorem singleIndex_injective : Function.Injective (singleIndex (r := r)) :=
  fun _ _ h => Option.some_injective _ (congrArg (fun s : Word r 1 1 => (s 0).1 0) h)

noncomputable def singleWord (u : Vec r) : Word r 1 1 → ℂ := ∑ i, Pi.single (singleIndex i) (u i)

@[simp] theorem singleWord_index (u : Vec r) (i : Fin r) : singleWord u (singleIndex i) = u i := by
  simp [singleWord,Pi.single_apply,singleIndex_injective.eq_iff]

theorem singleWord_other (u : Vec r) {s : Word r 1 1} (hs : s ∉ range singleIndex) : singleWord u s = 0 := by
  have he (i : Fin r) : s ≠ singleIndex i := fun h => hs ⟨i,h.symm⟩
  simp [singleWord,he]

theorem singleWord_injective : Function.Injective (singleWord (r := r)) := by
  intro u v h
  funext i
  simpa only [singleWord_index] using congrFun h (singleIndex i)

theorem integral_singleWord {u : Vec r} (hu : IntegralVec u) : IntegralVec (singleWord u) := by
  intro s
  by_cases h : s ∈ range singleIndex
  · obtain ⟨i,rfl⟩ := h
    rw [singleWord_index]
    exact hu i
  exact ⟨0,by rw [singleWord_other _ h,Int.cast_zero]⟩

theorem rho_singleIndex (A : Mat r) (i j : Fin r) : rho 1 1 A (singleIndex i) (singleIndex j) = A i j := by
  simp [rho,Plucker.power,Stack.block,act,pad,singleIndex]

private theorem rho_other (A : Mat r) {s : Word r 1 1} (hs : s ∉ range singleIndex) (j : Fin r) :
    rho 1 1 A s (singleIndex j) = 0 := by
  simp only [rho,Plucker.power,Fin.prod_univ_one,Stack.block,singleIndex,act]
  split
  next hc =>
    cases h : (s 0).1 0 with
    | none => simp [pad]
    | some i =>
      exfalso
      apply hs
      refine ⟨i,funext fun t => ?_⟩
      rw [Subsingleton.elim t 0]
      refine Prod.ext (funext fun b => ?_) hc.symm
      rw [Subsingleton.elim b 0]
      exact h.symm
  next => rfl

theorem rho_singleWord (A : Mat r) (u : Vec r) : (rho 1 1 A).mulVec (singleWord u) = singleWord (A.mulVec u) := by
  funext s
  have he : (rho 1 1 A).mulVec (singleWord u) s = ∑ j, rho 1 1 A s (singleIndex j) * u j := by
    change dotProduct (rho 1 1 A s) (∑ i, Pi.single (singleIndex i) (u i)) = _
    simp only [dotProduct_sum,dotProduct_single]
  rw [he]
  by_cases hs : s ∈ range singleIndex
  · obtain ⟨i,rfl⟩ := hs
    rw [singleWord_index]
    simp_rw [rho_singleIndex]
    rfl
  simp only [rho_other _ hs,zero_mul,Finset.sum_const_zero,singleWord_other _ hs]

theorem pair_singleWord (Q : Matrix (Fin r) (Fin r) ℚ) (v u : Vec r) :
    pair 1 1 Q (singleWord v) (singleWord u) = pairing Q v u := by
  rw [pair,rho_singleWord,pairing_eq_dotProduct]
  nth_rw 1 [singleWord]
  simp only [sum_dotProduct,single_dotProduct,singleWord_index]
  rfl

theorem filtered_singleWord (a : Fin r → ℤ) {B : Mat r} (hB : B.det ≠ 0) (u : Vec r) :
    (∀ s, weight 0 a s < 0 → (rho 1 1 B.adjugate).mulVec (singleWord u) s = 0) ↔ u ∈ step a B 0 := by
  have hb : B.adjugate = B.det • B⁻¹ := by
    rw [← one_mul B⁻¹,← smul_mul_assoc,← Matrix.adjugate_mul,mul_assoc,
      B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB),mul_one]
  have hi (i : Fin r) : weight 0 a (singleIndex i) < 0 ↔ ¬ 0 ≤ a i := by
    simp only [weight,label,singleIndex,Fin.sum_univ_one,Option.elim_some,sub_zero]
    omega
  rw [rho_singleWord,hb,Matrix.smul_mulVec,mem_step_iff a B (isUnit_iff_ne_zero.mpr hB)]
  constructor
  · intro h i hn
    have he := h _ ((hi i).mpr hn)
    rw [singleWord_index,Pi.smul_apply,smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hB
  intro h s hs
  by_cases he : s ∈ range singleIndex
  · obtain ⟨i,rfl⟩ := he
    rw [singleWord_index,Pi.smul_apply,h _ ((hi _).mp hs),smul_zero]
  exact singleWord_other _ he

end ZilberPink.Coordinates.Tensor
