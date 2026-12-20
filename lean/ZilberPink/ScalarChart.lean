import ZilberPink.MultisectionExtension
import ZilberPink.ProjectiveCompact

/-!
# An affine principal neighborhood of a prescribed point
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open MvPolynomial

structure ScalarChart (A : ModelObj) where
  j : Fin A.n
  cone : Set (Vec A.n)
  closed : IsClosed cone
  p : MvPolynomial (Fin A.n) ℂ
  inside : ∀ x, A.M.rep x j ≠ 0 → A.M.chart j x ∈ cone
  lift : ∀ w ∈ cone, w j = 1 → eval w p ≠ 0 → ∃ x, A.M.rep x j ≠ 0 ∧ A.M.chart j x = w

namespace ScalarChart

variable {A : ModelObj} (F : ScalarChart A)

def patch := {x | A.M.rep x F.j ≠ 0 ∧ eval (A.M.chart F.j x) F.p ≠ 0}

theorem exists_patch (x : A.X) : ∃ F : ScalarChart A, x ∈ F.patch := by
  obtain ⟨C,D,hC,hD,h⟩ := A.M.locallyClosed
  obtain ⟨j,hj⟩ : ∃ j, A.M.rep x j ≠ 0 := by
    by_contra! hn
    exact A.M.nonzero x (funext hn)
  have hw (y : A.X) (hy : A.M.rep y j ≠ 0) : A.M.chart j y ∈ C \ D := by
    have hn : A.M.chart j y ≠ 0 := fun hh => one_ne_zero ((div_self hy).symm.trans (congrFun hh j))
    exact (h _ hn).mpr ⟨y,_,inv_ne_zero hy,funext fun i => div_eq_inv_mul _ _⟩
  obtain ⟨E,he⟩ := hD.1
  have hn := (hw x hj).2
  rw [he,mem_setOf_eq] at hn
  push Not at hn
  obtain ⟨p,hp,hn⟩ := hn
  have hl (w : Vec A.n) (hc : w ∈ C) (hj' : w j = 1) (hv : eval w p ≠ 0) :
      ∃ y, A.M.rep y j ≠ 0 ∧ A.M.chart j y = w := by
    have hb : w ≠ 0 := fun hh => one_ne_zero (hj'.symm.trans (congrFun hh j))
    have hd : w ∉ D := by rw [he]; exact fun hh => hv (hh p hp)
    obtain ⟨y,a,ha,hy⟩ := (h _ hb).mp ⟨hc,hd⟩
    have he' (i) : w i = a * A.M.rep y i := congrFun hy i
    have ht : a * A.M.rep y j = 1 := (he' j).symm.trans hj'
    refine ⟨y,(mul_ne_zero_iff.mp (ht.symm ▸ one_ne_zero)).2,funext fun i => ?_⟩
    change A.M.rep y i / A.M.rep y j = _
    rw [← mul_div_mul_left _ _ ha,ht,div_one,← he']
  exact ⟨⟨j,C,hC.isClosed,p,fun y hy => (hw y hy).1,hl⟩,hj,hn⟩

end ScalarChart
end
end ZilberPink.Coordinates
