import ZilberPink.SpinSquareRoots
import ZilberPink.UpperCharts

/-!
# The integral rank-two variation obtained from a split ternary system

The root sections distinguish the two lifts of each projective
transition. Local constancy follows from their continuity and the
nonvanishing of the sections.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter
open scoped Topology Matrix.Norms.Frobenius
variable {P : Finset ℂ} {V : Variation (model P) 3}

namespace Roots
variable (L : Roots V) {i j x : Space P}

def change (i j x : Space P) : Square 2 ℤ := by
  classical
  exact if h : x ∈ L.patch i ∧ x ∈ L.patch j then (L.lift_exists h.1 h.2).choose else 1

theorem spec (hi : x ∈ L.patch i) (hj : x ∈ L.patch j) :
    (L.change i j x).det = 1 ∧ sym (L.change i j x) = L.matrix i j x ∧
      (cx (L.change i j x)).mulVec (L.g j (coord x)) = L.g i (coord x) := by
  rw [change,dif_pos ⟨hi,hj⟩]
  exact (L.lift_exists hi hj).choose_spec

theorem locallyConstant (hi : x ∈ L.patch i) (hj : x ∈ L.patch j) :
    (model P).Near x (fun y => L.change i j y = L.change i j x) := by
  let A := L.change i j x
  let f := fun t => (cx A).mulVec (L.g j t) + L.g i t
  have hc : ContinuousAt f (coord x) :=
    (((cx A).mulVecLin.toContinuousLinearMap.continuous.continuousAt.comp (L.analytic j x hj).continuousAt).add
      (L.analytic i x hi).continuousAt)
  have hn : f (coord x) ≠ 0 := by
    intro hh
    change (cx (L.change i j x)).mulVec _ + _ = 0 at hh
    rw [(L.spec hi hj).2.2] at hh
    have hk := congrFun hh 1
    exact (L.upper i x hi).ne (by simp only [Pi.add_apply,Pi.zero_apply] at hk;linear_combination hk / 2)
  have ha := V.locallyConstant i j x (L.subset _ hi) (L.subset _ hj)
  refine (((L.openPatch i x hi).and (L.openPatch j x hj)).and (ha.and (near_coord (hc.eventually_ne hn)))).mono
    fun y h => ?_
  obtain ⟨⟨hu,hv⟩,he,hh⟩ := h
  have hq : sq ((cx A).mulVec (L.g j (coord y))) = sq (L.g i (coord y)) := by
    rw [sq_action,←cx_sym,(L.spec hi hj).2.1,show L.matrix i j x = L.matrix i j y by rw [matrix,matrix,he]]
    exact L.oriented hu hv
  rcases sq_eq (L.upper i y hu).ne hq with h|h
  · exact (L.upper j y hv).unique ((L.spec hu hv).2.2.trans h.symm)
  exact (hh (show f (coord y) = 0 by unfold f;rw [h,neg_add_cancel])).elim

def atlas : UpperCharts (model P) where
  patch := L.patch
  covers := L.covers
  openPatch := L.openPatch
  change := L.change
  det _ _ _ hi hj := (L.spec hi hj).1
  id_change i x hi := (L.upper i x hi).unique (by rw [(L.spec hi hi).2.2,cx_one,one_mulVec])
  cocycle i j k x hi hj hk := (L.upper k x hk).unique (by
    rw [cx_mul,←mulVec_mulVec,(L.spec hj hk).2.2,(L.spec hi hj).2.2,(L.spec hi hk).2.2])
  locallyConstant _ _ _ hi hj := L.locallyConstant hi hj
  value i x := slope (L.g i (coord x))
  pos i x hi := L.upper i x hi
  mobius i j x hi hj := (L.upper i x hi).mobius (L.upper j x hj) (L.spec hi hj).2.2
  analytic i d g hg hi := by
    have ha := analyticAt_pi_iff.mp (hg.analytic_chart (j:=0) (by simp)) 1
    have hc : AnalyticAt ℂ (coord ∘ g) 0 := by simpa [Function.comp_def] using ha
    have hu := analyticAt_pi_iff.mp (L.analytic _ _ hi)
    exact ((hu 0).div (hu 1) (L.upper _ _ hi).ne).comp_of_eq hc rfl

theorem transition (hi : x ∈ L.patch i) (hj : x ∈ L.patch j) :
    sym (L.atlas.variation.transition hi hj).l =
      cx (act (L.J i)) * twist (V.transition (L.subset _ hi) (L.subset _ hj)).l * cx (act (L.J j)) := by
  change sym (cx (L.change i j x)) = _
  rw [←cx_sym,(L.spec hi hj).2.1,matrix,cx_mul,cx_mul,cx_twist]
  rfl

end Roots
end
end ZilberPink.Fuchsian.SpinSquare
