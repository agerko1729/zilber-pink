import ZilberPink.AffinePowerCoordinates
import ZilberPink.AffinePowerIso

/-!
# A regular isomorphism from a product to one principal open
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open Function Set PrimeChart
noncomputable section

variable {d t n : ℕ} {X : Type} [TopologicalSpace X] {M : ProjectiveModel X n}
    (p : Pol d) (q : Pol t)

theorem regular_of_vec {f : X → part p} {i : Fin n} (hi : ∀ x, M.rep x i ≠ 0)
    (h : ∀ k, ∃ j, ∀ x, vec p (f x) k = M.chart i x j) : M.RegularInCharts (model p) f := by
  choose g hg using h
  let a : Fin (d+1) → Fin n := Fin.cons i g
  intro x
  refine ⟨univ,i,0,fun k => MvPolynomial.X (a k),fun _ => 1,isOpen_univ,mem_univ _,?_⟩
  intro y _
  refine ⟨hi y,nonzero p _,fun k => ⟨by simp,?_⟩⟩
  rw [MvPolynomial.eval_X,map_one,div_one]
  induction k using Fin.cases with
  | zero => exact (div_self (nonzero p _)).trans (div_self (hi y)).symm
  | succ k => exact hg k y

theorem regular_join : ((model p).segre (model q)).RegularInCharts
    (model (productPolynomial p q)) (join p q) := by
  apply regular_of_vec _ (i := Segre.index 0 0)
    (fun x => ((model p).segre_nonzero_iff (model q)).mpr ⟨nonzero p x.fst,nonzero q x.snd⟩)
  intro i
  induction i using Fin.addCases with
  | left j =>
    refine ⟨Segre.index j.succ 0,fun x => ?_⟩
    rw [vec_join,Fin.append_left]
    exact (congrFun ((model p).segre_chart_col (model q) (nonzero q x.snd)) j.succ).symm
  | right j =>
    refine ⟨Segre.index 0 j.succ,fun x => ?_⟩
    rw [vec_join,Fin.append_right]
    exact (congrFun ((model p).segre_chart_row (model q) (nonzero p x.fst)) j.succ).symm

theorem regular_split : (model (productPolynomial p q)).RegularInCharts
    ((model p).segre (model q)) (split p q) := by
  let M := model (productPolynomial p q)
  have hp : M.RegularInCharts (model p) (fun x => (split p q x).fst) := by
    apply regular_of_vec p (nonzero _)
    exact fun k => ⟨(Fin.castAdd t k).succ,fun x => congrFun (vec_split_left p q x) k⟩
  have hq : M.RegularInCharts (model q) (fun x => (split p q x).snd) := by
    apply regular_of_vec q (nonzero _)
    exact fun k => ⟨(Fin.natAdd d k).succ,fun x => congrFun (vec_split_right p q x) k⟩
  exact hp.segreMk hq

def productIso (hp : p ≠ 0) (hq : q ≠ 0) :
    ModelObj.RegularIso ((obj p hp).product (obj q hq))
      (obj (productPolynomial p q) (productPolynomial_ne_zero p q hp hq)) :=
  ⟨productEquiv p q,regular_join p q,regular_split p q⟩

end
end ZilberPink.Coordinates.AffinePrincipal
