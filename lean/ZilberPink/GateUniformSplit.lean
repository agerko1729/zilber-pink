import ZilberPink.YYBalance
import ZilberPink.YYCodeEntropy

/-!
# Uniform independent digits via exact separation in the finite label space
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


variable {Ω Ω' E Y Z : Type}

/-- After a permutation, the digit is the last factor and the other
    reading ignores it. Both statements hold on every label. -/
def UniformSplit (e : Ω → E) (d : Ω → Z) : Prop :=
  ∃ (B : Type) (L : B × Z ≃ Ω) (u : B → E), ∀ x, e (L x) = u x.1 ∧ d (L x) = x.2

variable {e : Ω → E} {d : Ω → Z}

theorem UniformSplit.map (h : UniformSplit e d) (f : E → Y) : UniformSplit (f ∘ e) d := by
  obtain ⟨B,L,u,hu⟩ := h
  exact ⟨B,L,f ∘ u,fun x => ⟨congrArg f (hu x).1,(hu x).2⟩⟩

theorem UniformSplit.pull (h : UniformSplit e d) (f : Ω' ≃ Ω) :
    UniformSplit (e ∘ f) (d ∘ f) := by
  obtain ⟨B,L,u,hu⟩ := h
  exact ⟨B,L.trans f.symm,u,by simpa using hu⟩

variable [Fintype Ω] [Fintype Z]

theorem UniformSplit.mass_joint (h : UniformSplit e d) (a : E) (z : Z) :
    mass (fun x => (e x,d x)) (a,z) * Fintype.card Z = mass e a := by
  classical
  obtain ⟨B,L,u,hu⟩ := h
  haveI : Finite B := Finite.of_injective (fun b => L (b,z))
    (fun _ _ he => congrArg Prod.fst (L.injective he))
  letI := Fintype.ofFinite B
  rw [← mass_equiv L,← mass_equiv L e,mass_eq_sum,mass_eq_sum]
  simp only [Function.comp_apply,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  by_cases he : u b = a <;> simp [(hu _).1,(hu _).2,he]

theorem UniformSplit.entropy [Nonempty Ω] [Nonempty Z] (h : UniformSplit e d) :
    uniformEntropy d = Real.log (Fintype.card Z) := by
  classical
  apply entropy_of_balance
  intro z
  have hm := (h.map (fun _ => ())).mass_joint () z
  simp only [mass_eq_sum,Function.comp_apply,Prod.mk.injEq,true_and,ite_true,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hm
  rw [mass_eq_sum,div_eq_iff ((Nat.cast_pos.mpr Fintype.card_pos).ne'),inv_mul_eq_div,eq_div_iff ((Nat.cast_pos.mpr Fintype.card_pos).ne')]
  exact hm

end
end ZilberPink.Entropy
