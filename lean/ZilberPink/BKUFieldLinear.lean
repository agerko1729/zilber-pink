import ZilberPink.BKUFieldJet
import ZilberPink.IntegerRelationsTangent
import ZilberPink.SPSmooth

/-!
# A first-order witness linear in the fiber coordinates

Clearing a regular row's denominators preserves its simple zero.
The resulting polynomial is homogeneous linear in the added coordinates.
Failure of tangency also has an integral polynomial witness, which
need not have this linear form.
-/

namespace ZilberPink.Coordinates.FieldLinear

open MvPolynomial Specialization Filter
open scoped Topology
noncomputable section

local notation "K" => algebraicClosure ℚ ℂ

variable {m n r : ℕ} {g : Vec m → Vec n} {b u : Vec m → Vec r} {v : Vec m}

/-- This polynomial is a linear form in the last coordinates with
polynomial coefficients over the algebraic numbers in the first ones. -/
def polynomial (p : Fin r → MvPolynomial (Fin n) K) : MvPolynomial (Fin (n+r)) K :=
  ∑ i, rename (Fin.castAdd r) (p i) * X (Fin.natAdd n i)

theorem value_polynomial (p : Fin r → MvPolynomial (Fin n) K) (x : Vec n) (y : Vec r) :
    value (Fin.append x y) (polynomial p) = (fun i => value x (p i)) ⬝ᵥ y := by
  unfold polynomial dotProduct
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [value,coe_eval₂Hom,eval₂_mul,eval₂_X,eval₂_rename,Fin.append_right,
    Function.comp_def,Fin.append_left]

theorem common_denominator (hb : ∀ i, RegularOverAlgebraics g (fun t => b t i)) :
    ∃ (D : MvPolynomial (Fin n) K) (p : Fin r → MvPolynomial (Fin n) K),
      ∀ᶠ t in 𝓝 0, value (g t) D ≠ 0 ∧ ∀ i, value (g t) (p i) = value (g t) D * b t i := by
  classical
  have h (i) : ∃ p q : MvPolynomial (Fin n) K, ∀ᶠ t in 𝓝 0,
      value (g t) q ≠ 0 ∧ b t i = value (g t) p / value (g t) q := hb i
  choose p q h using h
  let D := ∏ i, q i
  let c := fun i => ∏ j ∈ Finset.univ.erase i, q j
  refine ⟨D,fun i => c i * p i,?_⟩
  filter_upwards [eventually_all.mpr h] with t h
  have hD : value (g t) D ≠ 0 := by
    unfold D
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (h i).1
  refine ⟨hD, fun i => ?_⟩
  have hi : c i * q i = D := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have he := (eq_div_iff (h i).1).mp (h i).2
  rw [←hi,map_mul,map_mul,←he]
  ring

variable (hg : AnalyticAt ℂ g 0) (hu : AnalyticAt ℂ u 0)
    (hb : ∀ i, RegularOverAlgebraics g (fun t => b t i))
    (h₀ : b 0 ⬝ᵥ u 0 = 0) (hd : fderiv ℂ (fun t => b t ⬝ᵥ u t) 0 v ≠ 0)

include hg hu hb h₀ hd

theorem exists_polynomial :
    ∃ p : Fin r → MvPolynomial (Fin n) K,
      (fun i => value (g 0) (p i)) ⬝ᵥ u 0 = 0 ∧
      fderiv ℂ (fun t => (fun i => value (g t) (p i)) ⬝ᵥ u t) 0 v ≠ 0 := by
  obtain ⟨D,p,h⟩ := common_denominator hb
  let f := fun t => b t ⬝ᵥ u t
  let a := fun t => value (g t) D
  have hf : AnalyticAt ℂ f 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => ((hb i).analyticAt hg).mul (analyticAt_pi_iff.mp hu i)
  have ha : AnalyticAt ℂ a 0 := (RegularOverAlgebraics.polynomial D).analyticAt hg
  have he : (fun t => (fun i => value (g t) (p i)) ⬝ᵥ u t) =ᶠ[𝓝 0] fun t => a t * f t := by
    filter_upwards [h] with t ht
    simp only [a,f,dotProduct,ht.2,mul_assoc,Finset.mul_sum]
  change f 0 = 0 at h₀
  refine ⟨p,?_,?_⟩
  · simpa only [h₀,mul_zero] using he.self_of_nhds
  rw [he.fderiv_eq,fderiv_fun_mul ha.differentiableAt hf.differentiableAt]
  change a 0 * fderiv ℂ f 0 v + f 0 * fderiv ℂ a 0 v ≠ 0
  rw [h₀,zero_mul,add_zero]
  exact mul_ne_zero h.self_of_nhds.1 hd

theorem not_mem_relationTangent :
    fderiv ℂ (fun t => Fin.append (g t) (u t)) 0 v ∉ relationTangent (Fin.append (g 0) (u 0)) := by
  obtain ⟨p,hp,hd'⟩ := exists_polynomial hg hu hb h₀ hd
  intro ht
  have hr : RegularOverAlgebraics (fun t => Fin.append (g t) (u t))
      (fun t => (fun i => value (g t) (p i)) ⬝ᵥ u t) :=
    (RegularOverAlgebraics.polynomial (polynomial p)).congr
      (Eventually.of_forall fun t => value_polynomial p (g t) (u t))
  exact hd' (hr.fderiv_zero_of_tangent (Segre.analyticAt_append hg hu) ht hp)

open ArithmeticDerivation

/-- One integer equation through the extended center detects the given
direction. No bound on its degree or coefficients is needed here. -/
theorem exists_integer :
    ∃ q : MvPolynomial (Fin (n+r)) ℤ, IntegerRelations.value (Fin.append (g 0) (u 0)) q = 0 ∧
      fderiv ℂ (fun t => IntegerRelations.value (Fin.append (g t) (u t)) q) 0 v ≠ 0 := by
  let z := fun t => Fin.append (g t) (u t)
  have hz : AnalyticAt ℂ z 0 := Segre.analyticAt_append hg hu
  obtain ⟨q,hq,ht⟩ := IntegerRelations.finite_integer_equations (z 0)
  have hn := not_mem_relationTangent hg hu hb h₀ hd
  change fderiv ℂ z 0 v ∉ relationTangent (z 0) at hn
  rw [ht] at hn
  obtain ⟨i,hi⟩ := not_forall.mp hn
  refine ⟨q i,hq i,?_⟩
  let F := fun y : Vec (n+r) => eval y (IntegerRelations.lift (q i))
  have hF : AnalyticAt ℂ F (z 0) := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
  have he : (fun t => IntegerRelations.value (z t) (q i)) = F ∘ z :=
    funext fun t => (IntegerRelations.eval_lift _ _).symm
  change fderiv ℂ (fun t => IntegerRelations.value (z t) (q i)) 0 v ≠ 0
  rw [he,fderiv_comp _ hF.differentiableAt hz.differentiableAt]
  exact hi

end
end ZilberPink.Coordinates.FieldLinear
