import ZilberPink.AAGLine
import ZilberPink.AffinePrincipalDimension

/-!
# A polynomial model of a punctured affine slice
-/

namespace ZilberPink.PathCover.AffineSlice

open Coordinates PolynomialOpen AffinePrincipal Set Function MvPolynomial
noncomputable section
variable {d : ℕ} {p : Poly d} (L : AffineSlice p)

def equation : Poly 1 := bind₁ (fun j => C (L.offset j) + X 0 * C (L.velocity j)) p

theorem eval_equation (x : Vec 1) : eval x L.equation = eval (L.vector (x 0)) p := by
  unfold equation
  change aeval x (bind₁ _ p) = aeval (L.vector (x 0)) p
  rw [aeval_bind₁]
  have he : (fun j => aeval x (C (L.offset j) + X 0 * C (L.velocity j))) = L.vector (x 0) := by
    ext j
    simp [vector]
  rw [he]

theorem equation_ne : L.equation ≠ 0 := by
  intro he
  have hh := L.eval_equation (fun _ => L.w.val)
  rw [he,map_zero] at hh
  exact (L.inc L.w).property (by rw [L.formula]; exact hh.symm)

private def scalar : Vec 1 ≃ₜ ℂ where
  toFun v := v 0
  invFun z := fun _ => z
  left_inv v := funext fun i => congrArg v (Subsingleton.elim 0 i)
  right_inv _ := rfl
  continuous_toFun := continuous_apply 0
  continuous_invFun := continuous_pi fun _ => continuous_id

private theorem scalar_mem (v : Vec 1) :
    v ∈ AffinePrincipal.region L.equation ↔ scalar v ∈ punctured L.P := by
  change eval v L.equation ≠ 0 ↔ v 0 ∉ L.P
  rw [L.eval_equation]
  refine ⟨L.valid _,fun h => ?_⟩
  let z : punctured L.P := ⟨v 0,h⟩
  have hh := (L.inc z).property
  rw [L.formula] at hh
  exact hh

def punctures : AffinePrincipal.region L.equation ≃ₜ punctured L.P := scalar.subtype L.scalar_mem

def parametrization (t : part L.equation) : part p :=
  into p (L.inc (L.punctures (back L.equation t)))

theorem regular_parametrization :
    (model L.equation).RegularInCharts (model p) L.parametrization := by
  let q (i : Fin d) : Poly 2 := C (L.offset i) + X 1 * C (L.velocity i)
  refine fun t => ⟨univ,0,0,Fin.cons 1 q,fun _ => 1,isOpen_univ,mem_univ _,fun u _ =>
    ⟨nonzero _ u,nonzero _ _,fun i => ?_⟩⟩
  simp only [map_one,ne_eq,one_ne_zero,not_false_eq_true,div_one,true_and]
  rw [parametrization,chart_into,L.formula]
  cases i using Fin.cases
  · simp
  simp only [Fin.cons_succ,q,map_add,map_mul,eval_C,eval_X]
  rfl

theorem full_range (x : AffinePrincipal.region p) (hx : x ∈ range L.inc) :
    into p x ∈ range L.parametrization := by
  obtain ⟨z,rfl⟩ := hx
  refine ⟨into _ (L.punctures.symm z),?_⟩
  rw [parametrization,back_into,L.punctures.apply_symm_apply]

end
end ZilberPink.PathCover.AffineSlice
