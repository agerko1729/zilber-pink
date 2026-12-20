import ZilberPink.RationalAdvanceColumn
import ZilberPink.RationalAdvancePath
import ZilberPink.AATLie
import ZilberPink.AAFEnd

/-! One marked sample in a closed irreducible input bounds its generic
height using the full Lie projector. The sample can have extra Hodge tensors. -/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set Function Filter GradingProjector
open scoped Topology
noncomputable section

open EndHodge
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

private theorem exists_path_over {x y z : B.X} {Y : Subvariety B.X}
    (γ : Path (B.M.point y) (B.M.point x)) (hy : y ∈ (Y : Set B.X))
    (hz : z ∈ (Y : Set B.X)) (hm : V.dimPointLie z = V.data.g Y) :
    ∃ η : Path (B.M.point z) (B.M.point x), pointGroup V.weight V.label (V.transportedFrame γ).val ⊆
      pointGroup V.weight V.label (V.transportedFrame η).val := by
  obtain ⟨δ,_,hg⟩ := V.groupPath_to_maximal_smooth B.smooth hy hz hm
  have hr : V.transportChange δ.symm = (V.transportChange δ).reverse :=
    RationalChange.eq_of_left_eq (V.transportChange_symm_l δ)
  refine ⟨δ.symm.trans γ,?_⟩
  rw [V.pointGroup_transportedFrame,V.pointGroup_transportedFrame]
  rintro _ ⟨T,hT,rfl⟩
  refine ⟨_,hg hT,?_⟩
  rw [V.transportChange_trans,RationalChange.comp_act,hr,RationalChange.reverse_act]

theorem height_of_sample (x : B.X) :
    ∃ C N : ℕ, ∀ (Y : Subvariety B.X) (y : B.X), y ∈ (Y : Set B.X) →
      ∀ (γ : Path (B.M.point y) (B.M.point x)) (U : ℕ), 1 ≤ U →
        (∀ i, (weilForm 0 (label (label V.label)) (form (form (V.Q x)))
           (action (action (V.transportedFrame γ).val)) i i).re ≤ U) →
        V.intrinsicHeight Y ≤ C*(1+U*lieDenominator V Y)^N := by
  obtain ⟨c,hc⟩ := column_bound V.weight V.label (V.Q x)
  obtain ⟨A,N,_,h⟩ := V.intrinsicHeight_of_lie_span (V.Q x)
  obtain ⟨a,ha⟩ := exists_nat_ge A
  refine ⟨a*(1+c)^N,N,fun Y y hy γ U hU hb => ?_⟩
  obtain ⟨z,hz,hm,P,d,hd,hi,hn⟩ := lieDenominator_spec V Y
  obtain ⟨η,hη⟩ := exists_path_over V γ hy hz hm
  obtain ⟨P',hp⟩ := transport_projector V η P
  have hB := V.polarized_transportedFrame γ
  have hD := V.polarized_transportedFrame η
  let hG := rational_pointGroup V.weight V.label _ hD.basis
  have hg : grade V.weight V.label (V.transportedFrame γ).val ∈ lieSpace hG :=
    lieSpace_mono (rational_pointGroup _ _ _ hB.basis) hG hη (grade_mem_lie _ _ _ hB.basis)
  obtain ⟨T,ht,hT⟩ := hc _ _ hB hU hb _ P' (GradingLie.rational_lie hG) (GradingLie.closed_lie hG)
    hg _ hd ((hp d).mp hi)
  let H := c*U*d.natAbs
  have hspan : Tensor.PointLieSpanBound hD H := ⟨_,T,ht,hT⟩
  have he := h Y z hz hm (V.transportChange η) (V.transportChange_integral η)
    (V.transportChange_isometry η) hD H hspan
  have hh : V.intrinsicHeight Y ≤ a*(1+H)^N := by
    apply (Nat.cast_le (α:=ℝ)).mp
    refine he.trans ?_
    push_cast
    gcongr
  refine hh.trans ?_
  rw [mul_assoc,←mul_pow,←hn]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  dsimp only [H]
  rw [add_mul,one_mul,mul_add,mul_one,←mul_assoc]
  omega


end
end ZilberPink.Coordinates.RationalAdvance
