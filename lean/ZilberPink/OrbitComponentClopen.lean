import ZilberPink.OrbitComponentEquations

/-!
# The arithmetic prime determined by a marking is locally constant
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Filter Separation Precision.DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q : ℕ} {π : Fin n → Fin q} {b : ℕ}

namespace ArithmeticPiece
variable {E : CoeffField} [NumberField E] {S : Set (Vec q)} (h : ArithmeticPiece E S)
    (hp : ∀ v ∈ S, (localIdeal E S v).IsPrime) {P : PrimeChart.Spec q} {x y : Vec q}
    (hx : x ∈ S) (he : Affine.ideal E P = localIdeal E S x)

include h hp hx he in
theorem mem_iff (hy : y ∈ S) :
    y ∈ Affine.Zeros E P ↔ localIdeal E S y = localIdeal E S x := by
  refine ⟨h.ideal_eq hx he hy (hp y hy),fun e p hp => ?_⟩
  exact localIdeal_self E hy ((he.trans e.symm) ▸ hp)

include h hp hx he in
theorem clopen : IsClopen ((Subtype.val : S → Vec q) ⁻¹' (S ∩ Affine.Zeros E P)) := by
  have ha : IsClosed (Affine.Zeros E P) := by
    unfold Affine.Zeros
    simp only [Set.setOf_forall,← MvPolynomial.eval_map]
    exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  have hh : (Subtype.val : S → Vec q) ⁻¹' (S ∩ Affine.Zeros E P) = Subtype.val ⁻¹' Affine.Zeros E P :=
    Set.ext (fun v => ⟨And.right,fun hv => ⟨v.2,hv⟩⟩)
  rw [hh]
  refine ⟨ha.preimage continuous_subtype_val,isOpen_iff_mem_nhds.mpr fun v hv => ?_⟩
  have hi := h.ideal_eq hx he v.property (hp _ v.property) hv
  have ht : Tendsto (Subtype.val : S → Vec q) (𝓝 v) (𝓝[S] v.val) := tendsto_nhdsWithin_iff.mpr
    ⟨continuous_subtype_val.continuousAt,.of_forall Subtype.property⟩
  exact (ht.eventually (localIdeal_near E S v.val)).mono fun w hw p hp => hw p ((he.trans hi.symm) ▸ hp)

end ArithmeticPiece
end
end ZilberPink.SheetReturns
