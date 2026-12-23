import ZilberPink.CoefficientMotionTangent
import ZilberPink.OWRelations
import ZilberPink.BKUFieldLinear
import ZilberPink.RegularMatrix

/-!
# Linear relation consistency in a parameter direction

The values of regular germs at the center give precisely the
generated field. Every relation in that field is therefore tested by
a regular row, whose denominators may be cleared at the center.
-/

/-!
## Lifting a field derivation on the span of finitely many numbers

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

/-! ## Testing relations by polynomials -/

namespace ZilberPink.Coordinates.FieldRelation

open Set Specialization MvPolynomial
noncomputable section

local notation "K" => algebraicClosure ℚ ℂ
variable {n r d : ℕ} {g : Vec d → Vec n}

theorem value_mem (w : Vec n) (p : MvPolynomial (Fin n) K) : value w p ∈ baseField w := by
  change eval₂ _ _ p ∈ _
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact (baseField w).algebraMap_mem a
  | add p q hp hq => rw [eval₂_add]; exact (baseField w).add_mem hp hq
  | mul_X p i hp =>
    rw [eval₂_mul,eval₂_X]
    exact (baseField w).mul_mem hp (IntermediateField.subset_adjoin _ _ (mem_range_self i))

theorem exists_regular_value (hg : ContinuousAt g 0) {x : ℂ} (hx : x ∈ baseField (g 0)) :
    ∃ f : Vec d → ℂ, RegularOverAlgebraics g f ∧ f 0 = x := by
  refine IntermediateField.adjoin_induction K
    (p := fun x _ => ∃ f : Vec d → ℂ, RegularOverAlgebraics g f ∧ f 0 = x) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    exact ⟨_,RegularOverAlgebraics.polynomial (X i),eval₂_X _ _ _⟩
  · intro a
    exact ⟨_,RegularOverAlgebraics.polynomial (C a),eval₂_C _ _ _⟩
  · rintro a b _ _ ⟨f,hf,rfl⟩ ⟨e,he,rfl⟩
    exact ⟨_,hf.add he,rfl⟩
  · rintro a _ ⟨f,hf,rfl⟩
    by_cases h : f 0 = 0
    · exact ⟨f,hf,by rw [h,inv_zero]⟩
    exact ⟨_,hf.inv hg h,rfl⟩
  · rintro a b _ _ ⟨f,hf,rfl⟩ ⟨e,he,rfl⟩
    exact ⟨_,hf.mul he,rfl⟩

variable {δ : ArithmeticDerivation} {u : Vec d → Vec r} {v : Vec d}
    (hg : AnalyticAt ℂ g 0) (hu : AnalyticAt ℂ u 0)
    (hδ : ArithmeticDerivation.evaluate (g 0) δ = fderiv ℂ g 0 v)

include hg hu hδ

theorem derivative_pair {a : Vec d → Vec r} (ha : ∀ j, RegularOverAlgebraics g (fun t => a t j)) :
    fderiv ℂ (fun t => a t ⬝ᵥ u t) 0 v =
      ∑ j, (a 0 j * fderiv ℂ u 0 v j + δ (a 0 j) * u 0 j) := by
  have hA := fun j => ((ha j).analyticAt hg).differentiableAt
  have hU := fun j => (analyticAt_pi_iff.mp hu j).differentiableAt
  unfold dotProduct
  rw [fderiv_fun_sum (fun j _ => (hA j).fun_mul (hU j)),ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_mul (hA j) (hU j),ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply,←(ha j).derivation_eq_fderiv hg hδ,fderiv_apply hu.differentiableAt]
  change a 0 j * fderiv ℂ u 0 v j + u 0 j * δ (a 0 j) = _
  rw [mul_comm (u 0 j)]

theorem consistent_iff_polynomial :
    Consistent (g 0) δ (u 0) (fderiv ℂ u 0 v) ↔
      ∀ p : Fin r → MvPolynomial (Fin n) K, (fun j => value (g 0) (p j)) ⬝ᵥ u 0 = 0 →
        fderiv ℂ (fun t => (fun j => value (g t) (p j)) ⬝ᵥ u t) 0 v = 0 := by
  constructor
  · intro h p h₀
    let a := fun t j => value (g t) (p j)
    have ha (j) : RegularOverAlgebraics g (fun t => a t j) := RegularOverAlgebraics.polynomial (p j)
    exact (derivative_pair hg hu hδ ha).trans (h (a 0) (fun j => value_mem _ _) h₀)
  intro h a ha h₀
  choose f hf he using fun j => exists_regular_value hg.continuousAt (ha j)
  let b := fun t j => f j t
  have he' : b 0 = a := funext he
  have hb : ∀ j, RegularOverAlgebraics g (fun t => b t j) := hf
  rw [←he',←derivative_pair hg hu hδ hb]
  by_contra hn
  obtain ⟨p,hp,hd⟩ := FieldLinear.exists_polynomial hg hu hb (by rwa [he']) hn
  exact hd (h p hp)

end
end ZilberPink.Coordinates.FieldRelation
