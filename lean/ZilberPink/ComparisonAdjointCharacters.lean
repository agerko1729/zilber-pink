import ZilberPink.ComparisonAdjointFiniteness
import ZilberPink.ComparisonTraceQuotient
import ZilberPink.AADFinite

/-!
# Selecting one source among varying moving systems

If fibers of the target come from moving adjoint systems on
a nonmeagre set, the original variations supplying the moving
parts may vary along with their ranks, weights and markings.
Finiteness of the trace characters at each rank lets one use
a single source for a nonmeagre set of representations.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {S : ModelObj} {s : ℕ} {W : Variation S.M s} {P : (r : ℕ) → Variation S.M r → Prop}

def movingRepresentedAt (W : Variation S.M s) (P : (r : ℕ) → Variation S.M r → Prop) (x : S.X) : Prop :=
  ∃ (r : ℕ) (V : Variation S.M r), P r V ∧ ∃ (z : S.X) (D : V.MonodromySplit S.smooth z),
    D.moving.variation.RepresentsAt W x

theorem exists_fixed_source (h : ¬ IsMeagre (S.M.value ⁻¹' {x | W.movingRepresentedAt P x})) :
    ∃ (r : ℕ) (V : Variation S.M r), P r V ∧ ¬ IsMeagre (S.M.value ⁻¹' {x | V.RepresentsAt W x}) := by
  by_contra! hu
  let x := S.M.point (Classical.arbitrary S.X)
  obtain ⟨T,hT,hg⟩ := S.M.finite_alphabet S.smooth x
  let e := Homeomorph.refl S.M.Points
  choose L hL he using fun r => TraceBound.finite_representatives S.smooth e x r hT hg {V | P r V}
  have hm : IsMeagre (⋃ (r : ℕ) (V ∈ (↑(L r) : Set (Variation S.M r))), S.M.value ⁻¹' {x | V.RepresentsAt W x}) :=
    isMeagre_iUnion (fun r => isMeagre_biUnion (L r).finite_toSet.countable (fun V hv => hu r V (hL r hv)))
  apply h
  refine hm.mono ?_
  rintro y ⟨r,V,hv,z,D,hy⟩
  obtain ⟨U,hU,he'⟩ := he r V hv
  obtain ⟨A⟩ := U.exists_monodromySplit_smooth S.smooth z
  have hq := (V.equalLoopTraces_of_pointed U e x he').symm.moving_quotient A D
  have hr : U.LocalHodgeRepresentation D.moving.variation :=
    (U.endSubsystem_representation S.smooth z A.moving).trans hq.representation
  exact mem_iUnion.mpr ⟨r,mem_iUnion₂.mpr ⟨U,hU,(hr.representsAt _).trans hy⟩⟩

theorem finiteOptima_of_moving_representations
    (h : ¬ IsMeagre (S.M.value ⁻¹' {x | W.movingRepresentedAt (fun _ V => V.FiniteOptima) x})) :
    W.FiniteOptima := by
  obtain ⟨_,_,hv,he⟩ := exists_fixed_source h
  exact finiteOptima_of_nonmeagre_representations he hv

theorem arithmeticJointFinite_of_moving_representations (hS : S.M.StableOverAlgebraics)
    (h : ¬ IsMeagre (S.M.value ⁻¹' {x | W.movingRepresentedAt (fun _ V => S.ArithmeticJointFinite V.asWeighted) x})) :
    S.ArithmeticJointFinite W.asWeighted := by
  obtain ⟨_,_,hv,he⟩ := exists_fixed_source h
  exact arithmeticJointFinite_of_nonmeagre_representations he hS hv

end
end ZilberPink.Coordinates.Variation
