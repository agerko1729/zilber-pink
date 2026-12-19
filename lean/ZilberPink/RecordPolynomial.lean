import ZilberPink.AffineMarkerRational
import ZilberPink.AffinePointPolynomial

/-!
# Polynomial maps of principal affine opens
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

abbrev RatPol := RationalPolynomial

def value (u : Vec n) : RatPol n →+* ℂ := (MvPolynomial.eval u).comp (rationalMap n)

@[simp] theorem value_X (u : Vec n) (j : Fin n) : value u (X j) = u j := by simp [value,rationalMap]

theorem value_bind (u : Vec n) (g : Fin d → RatPol n) (p : RatPol d) :
    value u (bind₁ g p) = value (fun i => value u (g i)) p := by
  have he : (value u).comp (bind₁ g).toRingHom = value (fun i => value u (g i)) := by
    ext i <;> simp [value,rationalMap]
  exact DFunLike.congr_fun he p

theorem polynomial_regular {p : Pol n} {q : Pol d} {hp : p ≠ 0} {hq : q ≠ 0}
    {f : (obj p hp).X → (obj q hq).X} (g : Fin d → Pol n)
    (he : ∀ x i, (back q (f x)).val i = eval (back p x).val (g i)) :
    (obj p hp).M.RegularInCharts (obj q hq).M f := by
  intro x
  refine ⟨univ,(0 : Fin (n+1)),(0 : Fin (d+1)),Fin.cons 1 (fun i => rename Fin.succ (g i)),
    fun _ => 1,isOpen_univ,mem_univ _,fun y _ => ⟨nonzero p _,nonzero q _,fun i => ?_⟩⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero,map_one,ne_eq,one_ne_zero,not_false_eq_true,div_one,true_and]
    exact div_self (nonzero q _)
  simp only [Fin.cons_succ,map_one,ne_eq,one_ne_zero,not_false_eq_true,div_one,true_and]
  change (model q).chart 0 (f y) j.succ = MvPolynomial.eval ((model p).chart 0 y) (rename Fin.succ (g j))
  rw [MvPolynomial.eval_rename]
  exact he y j

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
