import ZilberPink.IsogenyHeightDomain
import ZilberPink.IsogenyHeightIndexed
import ZilberPink.CMIndexDeterminant

/-!
# Reduced markings for direct sums

The original and reduced periods have the same modular
invariants. The integral change of basis identifies the
gradings. Length bounds therefore hold in either marking.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open UpperCharts Factors HodgeSum Tensor
variable {I K : Type} {u : I → ℂ} {v : K → ℂ} {r s : ℕ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {R : Matrix (Fin s) (Fin s) ℚ}
    {H : Mat r} {B : Mat s} {P : Decomposition a H u} {D : Decomposition b B v}
variable {L : ℕ}

def Reduced (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (H : Mat r) (u : I → ℂ) (L : ℕ) : Prop :=
  Polarized 1 a Q H ∧ ∃ e : RationalChange r, e.integral ∧
    (∀ x y, pairing Q (e.l.mulVec x) (e.l.mulVec y) = pairing Q x y) ∧
    ∃ (A : Mat r) (t : I → ℂ) (P : Decomposition a A t), Polarized 1 a Q A ∧
      grade 1 a (e.l*H) = grade 1 a A ∧ Indexed P ∧ (∀ i, (weilForm 1 a Q A i i).re ≤ L) ∧
      ∀ i, Related (periods u i) (t i) ∧ Delta.J (t i)+768 = jInvariant (u i)

theorem reduced_single :
    ∃ N : ℕ, ∀ {L}, 2 ≤ L → ∀ {x : ℂ}, x ∉ twice → Cost x L →
      Reduced label form (splitting ((Patch.pick x).value x)) (fun _ : Unit => x) (L^N) := by
  obtain ⟨N,h⟩ := exists_reduced_marking
  refine ⟨N,fun {L} hL {x} hx hc => ?_⟩
  obtain ⟨g,hg⟩ := h hL hx hc
  let z := (Patch.pick x).value x
  have hz : 0 < z.im := (Patch.pick x).positive_value (PlaneGraph.mem_pick hx)
  have hd : 0 < (g:MatZ).det := by rw [g.property]; exact zero_lt_one
  have ht := frac_pos hd hz
  let e := modularChange g
  refine ⟨polarized hz,e,modularChange_integral g,modularChange_isometry g,_,_,
    Decomposition.single ht,polarized ht,modularChange_grade g hz,indexed_single ht,?_,fun _ => ?_⟩
  · simpa only [Nat.cast_pow] using hg
  refine ⟨⟨e,(frac_eq_iff_matches hd hz).mp rfl⟩,?_⟩
  rw [Delta.modular_J.frac g hz]
  exact Delta.J_patch _ (PlaneGraph.mem_pick hx)

theorem Reduced.reindex (h : Reduced a Q H u L) (f : K → I) (hf : Function.Surjective f)
    (he : ∀ i, v i = u (f i)) : Reduced a Q H v L := by
  obtain ⟨hp,e,hi,hq,A,t,P,hA,hg,hP,hw,hr⟩ := h
  refine ⟨hp,e,hi,hq,A,t ∘ f,P.reindex f hf (fun _ => rfl),hA,hg,hP.reindex f hf (fun _ => rfl),
    hw,fun i => ?_⟩
  unfold periods
  rw [he]
  exact hr _

theorem Reduced.plus (h : Reduced a Q H u L) (h' : Reduced b R B v L) :
    Reduced (Fin.append a b) (block Q R) (block H B) (Sum.elim u v) L := by
  obtain ⟨hp,e,hi,hq,A,t,P,hA,hg,hP,hw,hr⟩ := h
  obtain ⟨hk,f,hj,hs,C,w,D,hC,hl,hD,hd,hn⟩ := h'
  have he := hp.of_rational_isometry hp e hq
  have hf := hk.of_rational_isometry hk f hs
  refine ⟨hp.block hk,e.blockChange f,RationalChange.blockChange_integral hi hj,?_,_,_,
    P.plus D,hA.block hC,?_,hP.plus hD,?_,?_⟩
  · intro x y
    change pairing _ ((block e.l f.l).mulVec x) ((block e.l f.l).mulVec y) = _
    rw [pairing_block,pairing_block,left_mulVec,left_mulVec,right_mulVec,right_mulVec,hq,hs]
  · change grade _ _ (block e.l f.l * block H B) = _
    rw [block_mul,grade_block _ _ _ he.basis hf.basis,grade_block _ _ _ hA.basis hC.basis,hg,hl]
  · intro i
    rw [weil_block hA.basis hC.basis]
    induction i using Fin.addCases
    · rw [block_ll]; exact hw _
    rw [block_rr]; exact hd _
  rintro (i|j)
  · exact hr i
  exact hn j

end
end ZilberPink.Legendre.IsogenyHeight
