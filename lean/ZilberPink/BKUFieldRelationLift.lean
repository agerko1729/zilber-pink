import ZilberPink.CoefficientMotionTangent
import ZilberPink.OWRelations

/-!
# Lifting a field derivation on the span of finitely many numbers

The operator on complex numbers is additive. It obeys a product
rule when the first factor belongs to the generated field. There
is no product rule imposed for arbitrary pairs of complex numbers.
-/

namespace ZilberPink.Coordinates.FieldRelation

open Set
noncomputable section

variable {n r : ℕ}

abbrev baseField (w : Vec n) := IntermediateField.adjoin (algebraicClosure ℚ ℂ) (range w)

variable (w : Vec n) (δ : ArithmeticDerivation) (b v : Vec r)

/-- The module product rule, with prescribed values on a finite list. -/
def Lifts : Prop :=
  ∃ L : ℂ →+ ℂ, (∀ a ∈ baseField w, ∀ x, L (a * x) = a * L x + δ a * x) ∧
    ∀ j, L (b j) = v j

/-- Every homogeneous linear relation over the base field has zero
first derivative at the prescribed velocities. -/
def Consistent : Prop :=
  ∀ a : Vec r, (∀ j, a j ∈ baseField w) → a ⬝ᵥ b = 0 →
    ∑ j, (a j * v j + δ (a j) * b j) = 0

theorem lifts_iff_consistent : Lifts w δ b v ↔ Consistent w δ b v := by
  constructor
  · rintro ⟨L,hL,hv⟩ a ha he
    have ht := congrArg L he
    simp only [dotProduct,map_sum,map_zero] at ht
    rw [←ht]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hL _ (ha j),hv]
  intro h
  let K := baseField w
  let y := fun j => v j - δ (b j)
  have ht (c : Fin r → K) (hc : ∑ j, c j • b j = 0) : ∑ j, c j • y j = 0 := by
    let a := fun j => (c j : ℂ)
    have ha : a ⬝ᵥ b = 0 := hc
    have h₁ := h a (fun j => (c j).property) ha
    have h₂ := congrArg δ ha
    simp only [dotProduct,map_sum,map_zero,δ.leibniz,smul_eq_mul] at h₂
    calc
      _ = ∑ j, ((a j * v j + δ (a j) * b j) - (a j * δ (b j) + b j * δ (a j))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        change a j * (v j - δ (b j)) = _
        ring
      _ = 0 := by rw [Finset.sum_sub_distrib,h₁,h₂,sub_self]
  obtain ⟨T,hT⟩ := OrbitDescent.exists_linear_of_relations b y ht
  let L := δ.toLinearMap.toAddMonoidHom + T.toAddMonoidHom
  refine ⟨L,?_,?_⟩
  · intro a ha x
    have he : T (a * x) = a * T x := T.map_smul (⟨a,ha⟩ : K) x
    change δ (a * x) + T (a * x) = a * (δ x + T x) + δ a * x
    rw [δ.leibniz,smul_eq_mul,smul_eq_mul,he]
    ring
  intro j
  change δ (b j) + T (b j) = v j
  rw [hT]
  unfold y
  abel

end
end ZilberPink.Coordinates.FieldRelation
