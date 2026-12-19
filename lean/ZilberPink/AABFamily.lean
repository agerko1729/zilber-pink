import ZilberPink.AABMonic
import ZilberPink.MonicFamily
import ZilberPink.YPBasis

/-!
# A global section of the complement of a monic hypersurface

The Cauchy root bound leaves a continuous choice of a point
on every vertical line, including the exceptional fibers.
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Coordinates Set MvPolynomial
open scoped Topology

noncomputable section

variable {n : ℕ} (f : Polynomial (Poly n))

def roots (x : Vec n) : Finset ℂ := (f.map (eval x)).roots.toFinset

def region : Set (Vec (n+1)) := {y | f.eval₂ (eval (Fin.tail y)) (y 0) ≠ 0}

theorem as_polynomial : region f = {y | eval y ((finSuccEquiv ℂ n).symm f) ≠ 0} := by
  ext y
  change f.eval₂ _ _ ≠ 0 ↔ _
  rw [← PrimeChart.eval_cons,Fin.cons_self_tail]
  rfl

theorem open_region : IsOpen (region f) := by
  rw [as_polynomial]
  exact isOpen_ne_fun ((finSuccEquiv ℂ n).symm f).continuous_eval continuous_const

def sectionBound (x : Vec n) : NNReal := (∑ j ∈ Finset.range f.natDegree, ‖eval x (f.coeff j)‖₊) + 1

def sectionValue (x : Vec n) : ℂ := ((sectionBound f x : ℝ) : ℂ)

theorem continuous_sectionValue : Continuous (sectionValue f) := by
  unfold sectionValue sectionBound
  exact Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp
    ((continuous_finsetSum _ (fun j _ => (f.coeff j).continuous_eval.nnnorm)).add continuous_const))

variable {f} (hm : f.Monic)

include hm in
theorem mem_roots {x : Vec n} {z : ℂ} : z ∈ roots f x ↔ f.eval₂ (eval x) z = 0 := by
  rw [roots,Multiset.mem_toFinset,Polynomial.mem_roots (hm.map _).ne_zero,Polynomial.eval₂_eq_eval_map]
  rfl

include hm in
theorem mem_region {x : Vec n} {z : ℂ} : Fin.cons z x ∈ region f ↔ z ∈ punctured (roots f x) := by
  simp [region,punctured,mem_roots hm]

include hm in
theorem avoids (x : Vec n) : sectionValue f x ∈ punctured (roots f x) := by
  intro h
  let p := f.map (eval x)
  have hp : p.Monic := hm.map _
  have hd : p.natDegree = f.natDegree := hm.natDegree_map _
  have hr : p.IsRoot (sectionValue f x) := (Polynomial.mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp h)
  have hb : p.cauchyBound ≤ sectionBound f x := by
    rw [Polynomial.cauchyBound,hd,hp.leadingCoeff,nnnorm_one,div_one]
    unfold sectionBound
    refine add_le_add_left (Finset.sup_le fun j hj => ?_) 1
    rw [show p.coeff j = eval x (f.coeff j) from Polynomial.coeff_map _ _]
    exact Finset.single_le_sum (f := fun i => ‖eval x (f.coeff i)‖₊) (fun _ _ => zero_le) hj
  have ht := (hr.norm_lt_cauchyBound hp.ne_zero).trans_le hb
  have he : ‖sectionValue f x‖₊ = sectionBound f x := by
    apply NNReal.eq
    simp [sectionValue]
  exact lt_irrefl _ (he ▸ ht)

def atFiber (x : Vec n) : C(punctured (roots f x),region f) where
  toFun z := ⟨Fin.cons z.val x,(mem_region hm).mpr z.property⟩
  continuous_toFun := by fun_prop

def atSection : C(Vec n,region f) where
  toFun x := atFiber hm x ⟨sectionValue f x,avoids hm x⟩
  continuous_toFun := by
    have h := continuous_sectionValue f
    change Continuous (fun x => (⟨Fin.cons (sectionValue f x) x,_⟩ : region f))
    fun_prop

end
end ZilberPink.PathCover.PolynomialOpen
