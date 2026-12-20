import ZilberPink.EllipticDyadicRank
import ZilberPink.ConjugateTannakaAdjoint

/-! Arithmetic presentations and dyadic moving adjoints from rank-two systems with arbitrary algebraic punctures. -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Arithmetic Fuchsian Fuchsian.FilteredLine Tannakian

variable {P : Finset ℂ} {r s : ℕ} (hp : ∀ z ∈ P, IsAlgebraic ℚ z)
  {x : Space P} (hx : IsAlgebraic ℚ (planePoint x).val) {V : Variation (model P) r}

theorem hodgeReturns (hr : r ≤ 2) : HodgeReturns hp hx V :=
  (finite_traceOrbit_iff_hodgeReturns hp hx V).mp (finite_traceOrbit hp V hr hx)

theorem both (D : V.MonodromySplit (smooth P) x) (hr : r ≤ 2) :
    HasAdjoint hp hx D ∧ ∃ T, Presents D D.moving.variation.label T ∧ Defined P T :=
  ⟨hasAdjoint_of_finiteTrace hp hx D (finite_traceOrbit hp V hr hx),arithmetic_rank_le_two hp D hr⟩

theorem both_of_joint (D : V.MonodromySplit (smooth P) x) {I : Type} {d : I → ℕ}
    (U : ∀ i, Variation (model P) (d i)) (hd : ∀ i, d i ≤ 2)
    (H : Subgroup ((model P).Loops x)) (hi : H.FiniteIndex)
    (h : matrixTrace ((V.piMatrices ((model P).point x)).comp H.subtype) ∈
      joint (fun i => ((U i).piMatrices ((model P).point x)).comp H.subtype)) :
    HasAdjoint hp hx D ∧ ∃ T, Presents D D.moving.variation.label T ∧ Defined P T := by
  let E i := Classical.choice ((U i).exists_monodromySplit_smooth (smooth P) x)
  exact both_of_joint_restriction hp hx D U E (fun i => both hp hx (E i) (hd i)) H hi h

theorem both_of_virtual (D : V.MonodromySplit (smooth P) x) (W : Variation (model P) s) (hs : s ≤ 2)
    (h : VirtuallyTensorSubquotient (W.piMatrices ((model P).point x)) (V.piMatrices ((model P).point x))) :
    HasAdjoint hp hx D ∧ ∃ T, Presents D D.moving.variation.label T ∧ Defined P T := by
  obtain ⟨H,hH,ht⟩ := h
  exact both_of_joint hp hx D (fun _ : Unit => W) (fun _ => hs) H hH (coefficients_le_joint _ () ht.character_mem)

end
end ZilberPink.EllipticDyadic
