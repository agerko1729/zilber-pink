import ZilberPink.MomentAlgebra

/-!
# Mixed moments determine a finite list up to permutation

After matching one value we subtract its monomials from each
moment and match the remaining lists. This retains multiplicity
when values coincide.
-/

namespace ZilberPink.ComplexGerms

open Coordinates Filter Set OrbitSymmetric
open scoped Topology

variable {N n : ℕ}

/-- The mixed power sums of the entries of a list. -/
noncomputable def sheetMoments (u : Fin N → Vec n) (b : Fin n → ℕ) : ℂ :=
  ∑ i, monomial b (u i)

theorem continuous_sheetMoments : Continuous (sheetMoments (N := N) (n := n)) := by
  apply continuous_pi
  intro b
  unfold sheetMoments monomial
  fun_prop

theorem sheetMoments_perm (u : Fin N → Vec n) (e : Equiv.Perm (Fin N)) :
    sheetMoments (u ∘ e) = sheetMoments u :=
  funext fun b => Equiv.sum_comp e (fun i => monomial b (u i))

private def fixFirst (e : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N + 1)) where
  toFun := Fin.cases 0 fun i => (e i).succ
  invFun := Fin.cases 0 fun i => (e.symm i).succ
  left_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem exists_perm_of_sheetMoments {u v : Fin N → Vec n} (h : sheetMoments u = sheetMoments v) :
    ∃ e : Equiv.Perm (Fin N), u = v ∘ e := by
  induction N with
  | zero => exact ⟨1, Subsingleton.elim _ _⟩
  | succ N ih =>
    obtain ⟨j, hj⟩ : ∃ j, v j = u 0 :=
      MomentAlgebra.exists_eq_of_moments (X := fun i (p : Fin (N + 1) → Vec n) => p i)
        (u := u) (v := v) (fun b => congrFun h (fun i => (b i).val)) 0
    let s := Equiv.swap 0 j
    let w := v ∘ s
    have hw : w 0 = u 0 := by simpa [w, s] using hj
    have hh : sheetMoments u = sheetMoments w := h.trans (sheetMoments_perm v s).symm
    have ht : sheetMoments (Fin.tail u) = sheetMoments (Fin.tail w) := by
      funext b
      have hb := congrFun hh b
      simp only [sheetMoments, Fin.sum_univ_succ, hw] at hb
      exact add_left_cancel hb
    obtain ⟨e, he⟩ := ih ht
    refine ⟨(fixFirst e).trans s, funext fun i => ?_⟩
    change u i = w (fixFirst e i)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hw.symm
    · exact congrFun he j

end ZilberPink.ComplexGerms
