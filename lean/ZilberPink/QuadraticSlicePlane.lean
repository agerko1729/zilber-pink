import ZilberPink.TubePrincipalRoots
import ZilberPink.MatchingLineLoops
import ZilberPink.ArithmeticLinePlane

/-!
# Quadratic parametrizations of principal opens by punctured planes
-/

namespace ZilberPink.PathCover.QuadraticSlice

open Coordinates PolynomialOpen AffinePrincipal Set Function MvPolynomial
noncomputable section
variable {d : ℕ} {p : Poly d} (q : AffinePrincipal.region p) (a b : Vec d)

def vector (t : ℂ) := q.val + t • a + t^2 • b

def equation : Poly 1 := bind₁ (fun j => C (q.val j) + X 0 * C (a j) + X 0 ^ 2 * C (b j)) p

theorem eval_equation (x : Vec 1) : eval x (equation q a b) = eval (vector q a b (x 0)) p := by
  unfold equation
  change aeval x (bind₁ _ p) = aeval (vector q a b (x 0)) p
  rw [aeval_bind₁]
  have he : (fun j => aeval x (C (q.val j) + X 0 * C (a j) + X 0 ^ 2 * C (b j))) = vector q a b (x 0) := by
    ext j
    simp [vector]
  rw [he]

theorem equation_ne : equation q a b ≠ 0 := by
  intro he
  have hh := eval_equation q a b (fun _ => 0)
  rw [he,map_zero] at hh
  exact q.property (by simpa [vector] using hh.symm)

def poles := punctureSet (equation q a b)

theorem valid (t : ℂ) : t ∉ poles q a b ↔ vector q a b t ∈ AffinePrincipal.region p := by
  rw [poles,in_punctureSet _ (equation_ne q a b),eval_equation]
  rfl

theorem zero_valid : (0 : ℂ) ∉ poles q a b := (valid q a b 0).mpr (by simp [vector])

def center : punctured (poles q a b) := ⟨0,zero_valid q a b⟩

def inc : C(punctured (poles q a b),AffinePrincipal.region p) where
  toFun t := ⟨vector q a b t.val,(valid q a b t.val).mp t.property⟩
  continuous_toFun := by unfold vector; fun_prop

theorem inc_center : inc q a b (center q a b) = q := by
  apply Subtype.ext
  change vector q a b 0 = _
  simp [vector]

def mapPlane (z : AffineLine.Space (poles q a b)) : part p :=
  into p (inc q a b (AffineLine.planePoint z))

theorem regular : (AffineLine.model (poles q a b)).RegularInCharts (model p) (mapPlane q a b) := by
  let g (i : Fin d) : Poly 2 := C (q.val i) + X 1 * C (a i) + X 1 ^ 2 * C (b i)
  refine fun t => ⟨univ,0,0,Fin.cons 1 g,fun _ => 1,isOpen_univ,mem_univ _,fun u _ =>
    ⟨by simp,nonzero _ _,fun i => ?_⟩⟩
  simp only [map_one,ne_eq,one_ne_zero,not_false_eq_true,div_one,true_and]
  rw [mapPlane,chart_into,AffineLine.chart_zero]
  cases i using Fin.cases
  · simp
  simp only [Fin.cons_succ,g,map_add,map_mul,map_pow,eval_C,eval_X]
  rfl

theorem loops_of_inc (hp : p ≠ 0) (hl : Surjective (FundamentalGroup.map (inc q a b) (center q a b)))
    (x : (AffineLine.model (poles q a b)).Points) :
    Surjective (FundamentalGroup.map (regular q a b).onPoints x) := by
  let P := poles q a b
  let A := obj p hp
  let e := (AffineLine.classicalLine P).symm
  let j : C((AffineLine.model P).Points,punctured P) := ⟨e,e.continuous⟩
  let h : C(AffinePrincipal.region p,A.M.Points) := ⟨points p,(points p).continuous⟩
  have he : (regular q a b).onPoints = h.comp ((inc q a b).comp j) := rfl
  rw [he]
  have hj : Surjective (FundamentalGroup.map j x) :=
    (bijective_loops (TraceBound.base_hasBasis (AffineLine.smooth P)) (hasBasis_of_isOpen (isOpen_punctured P)) e _).2
  letI := pathConnected_punctured P
  have hi := surjective_change_point (inc q a b) (PathConnectedSpace.somePath (center q a b) (j x)) hl
  have hh : Surjective (FundamentalGroup.map h ((inc q a b) (j x))) :=
    (bijective_loops (hasBasis_of_isOpen (isOpen_ne_fun p.continuous_eval continuous_const))
      (TraceBound.base_hasBasis A.smooth) (points p) _).2
  exact surjective_comp hh (surjective_comp hi hj)

end
end ZilberPink.PathCover.QuadraticSlice
