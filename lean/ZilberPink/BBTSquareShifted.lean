import ZilberPink.BBTSquareQuarticRegular
import ZilberPink.BBTSquareQuarticImage
import ZilberPink.BBTSquareNodes

/-!
# Singular classes of the shifted Legendre pair at product level
-/

namespace ZilberPink.Legendre.ShiftPlane

open Coordinates Set Function AffineLine
noncomputable section

theorem product_monodromy (z : Space triple) : pair.monodromyGroup z ≤ ModularSquare.level :=
  ModularSquare.monodromy_le_level first second z

theorem product_level (z : Space triple) : pair.ArithmeticLevel (smooth triple) z ModularSquare.level :=
  ModularSquare.arithmetic_level first second (smooth triple) z (pair_ranks z).2.2

theorem product_singular_iff (z x : Space triple) :
    pair.chosenPeriodMap (product_monodromy z) x ∈ pair.hodgeSingular (product_monodromy z) ↔ values x ∈ nodes := by
  have h := ModularSquare.singular_iff first second (smooth triple) (pair_ranks z).2.2 z x
  change _ ↔ ¬ ComplexGerms.RegularAt (closure (range values)) (values x) (pair.data.p (whole _)).toNat at h
  rw [j_range,closed_quartic.closure_eq,(pair_ranks z).2.1] at h
  exact h.trans (irregular_iff (j_range ▸ mem_range_self x))

def classOf (z : Space triple) (w : Vec 2) : FlagQuotient pair.label ModularSquare.level :=
  PolarizedQuotient.forget ModularSquare.level
    ((ModularSquare.jPlane (ModularSquare.fullDomain first second (smooth triple) (pair_ranks z).2.2 z)).symm w).val

theorem injective_classOf (z : Space triple) : Injective (classOf z) :=
  (PolarizedQuotient.forget_injective _).comp (Subtype.val_injective.comp
    (ModularSquare.jPlane (ModularSquare.fullDomain first second (smooth triple) (pair_ranks z).2.2 z)).symm.injective)

theorem classOf_values (z x : Space triple) :
    classOf z (values x) = pair.chosenPeriodMap (product_monodromy z) x := by
  let T := ModularSquare.jPlane (ModularSquare.fullDomain first second (smooth triple) (pair_ranks z).2.2 z)
  let u := pair.hodgePeriodMap (product_monodromy z) (smooth triple) ((model triple).point x)
  have he : T u = values x := ModularSquare.period first second (smooth triple) (pair_ranks z).2.2 z x
  change PolarizedQuotient.forget _ (T.symm (values x)).val = _
  rw [← he,T.symm_apply_apply]
  exact pair.forget_polarizedPeriodMap _ _

theorem singular_eq_nodes (z : Space triple) :
    pair.hodgeSingular (product_monodromy z) = classOf z '' nodes := by
  let S := pair.domainPeriodImage (product_monodromy z) (pair.hodgeDomain z) (whole _)
  let hD := ModularSquare.fullDomain first second (smooth triple) (pair_ranks z).2.2 z
  have he : ModularSquare.invariant '' S = quartic :=
    (ModularSquare.image_eq first second (smooth triple) (pair_ranks z).2.2 z).trans j_range
  have he' : ModularSquare.invariant '' closure S = quartic :=
    ((ModularSquare.jPlane hD).image_closure S).trans ((congrArg closure he).trans closed_quartic.closure_eq)
  apply Subset.antisymm
  · rintro _ ⟨y,⟨hy,hn⟩,rfl⟩
    have hh : ModularSquare.invariant y ∈ quartic := he' ▸ mem_image_of_mem ModularSquare.invariant hy
    have ht : ModularSquare.invariant y ∈ nodes := (irregular_iff hh).mp fun h =>
      hn ⟨1,(ModularSquare.regular_iff hD hy 1).mpr (he'.symm ▸ h)⟩
    refine ⟨_,ht,?_⟩
    exact congrArg (fun t => PolarizedQuotient.forget ModularSquare.level t.val)
      ((ModularSquare.jPlane hD).symm_apply_apply y)
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨x,rfl⟩ := j_range.symm ▸ nodes_subset hp
  rw [classOf_values,product_singular_iff]
  exact hp

theorem singular_ncard (z : Space triple) : (pair.hodgeSingular (product_monodromy z)).ncard = 3 := by
  rw [singular_eq_nodes,ncard_image_of_injective _ (injective_classOf z),ncard_nodes]

end
end ZilberPink.Legendre.ShiftPlane
