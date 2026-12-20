import ZilberPink.MatchingOneTranslate
import ZilberPink.ClosedFamilyPlane

/-!
# The one-dimensional affine hypersurface complement as a punctured plane
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable (p : Pol 1) (hp : p ≠ 0)

def univariate : Polynomial ℂ := eval₂ Polynomial.C (fun _ => Polynomial.X) p

theorem eval_univariate (t : ℂ) : (univariate p).eval t = eval (fun _ => t) p := by
  change Polynomial.evalRingHom t (eval₂ _ _ p) = _
  rw [eval₂_comp_left]
  have h : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id _ := by ext; simp
  have h' : (Polynomial.evalRingHom t) ∘ (fun _ : Fin 1 => Polynomial.X) = fun _ => t := by funext; simp
  rw [h,h']
  rfl

include hp in
theorem univariate_ne : univariate p ≠ 0 := by
  intro he
  apply hp
  apply MvPolynomial.funext
  intro v
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  rw [hv,← eval_univariate,he,Polynomial.eval_zero,map_zero]

def punctureSet := (univariate p).roots.toFinset

include hp in
theorem in_punctureSet (t : ℂ) : t ∈ punctureSet p ↔ eval (fun _ => t) p = 0 := by
  rw [punctureSet,Multiset.mem_toFinset,Polynomial.mem_roots (univariate_ne p hp),Polynomial.IsRoot,eval_univariate]

def unpunctured (x : AffineLine.Space (punctureSet p)) : part p :=
  into p ⟨fun _ => AffineLine.coord x,fun he => AffineLine.coord_notMem x ((in_punctureSet p hp _).mpr he)⟩

theorem value_unpunctured (x : AffineLine.Space (punctureSet p)) :
    value p (unpunctured p hp x) = AffineLine.coord x := by
  rw [value,unpunctured,back_into]

theorem surjective_unpunctured : Surjective (unpunctured p hp) := by
  intro y
  have hv : (back p y).val = fun _ => value p y := funext fun i => congrArg (back p y).val (Subsingleton.elim i 0)
  have hn : value p y ∉ punctureSet p := by
    intro h
    apply (back p y).property
    rw [hv]
    exact (in_punctureSet p hp _).mp h
  refine ⟨AffineLine.of _ hn,value_injective p ?_⟩
  rw [value_unpunctured,AffineLine.coord_of]

end AffinePrincipal
end
end ZilberPink.Coordinates
