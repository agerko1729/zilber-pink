import ZilberPink.BBTSquareHyperbola
import ZilberPink.BBTSquarePeriod
import ZilberPink.CMExplicitLocus

/-!
# Both atypical tests for the reciprocal Legendre pair at product level
-/

namespace ZilberPink.Legendre.Reciprocal

open Set Function Coordinates AffineLine
noncomputable section

theorem product_monodromy (z : Line) : system.monodromyGroup z ≤ ModularSquare.level :=
  ModularSquare.monodromy_le_level left right z

theorem product_level (z : Line) : system.ArithmeticLevel (smooth poles) z ModularSquare.level :=
  ModularSquare.arithmetic_level left right (smooth poles) z (ranks z).2.2

theorem j_range : range (ModularSquare.values left right) = hyperbola := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    exact j_product (coord_notMem x)
  intro hw
  obtain ⟨x,hx,hx',he⟩ := exists_jInvariant (w 0)
  have hn : jInvariant x ≠ 1728 := he ▸ first_ne hw
  have hp : x ∉ poles := by
    simp only [poles,Finset.mem_insert,Finset.mem_singleton,not_or]
    refine ⟨hx,hx',?_,?_,?_⟩ <;> rintro rfl <;> norm_num [jInvariant] at hn
  let t : Line := of x hp
  exact ⟨t,eq_of_first (j_product hp) hw he⟩

theorem product_singular_empty (z : Line) : system.hodgeSingular (product_monodromy z) = ∅ := by
  let D := system.hodgeDomain z
  let S := system.domainPeriodImage (product_monodromy z) D (whole Line)
  have hd := ModularSquare.fullDomain left right (smooth poles) (ranks z).2.2 z
  have he : ModularSquare.invariant '' S = hyperbola :=
    (ModularSquare.image_eq left right (smooth poles) (ranks z).2.2 z).trans j_range
  have he' : ModularSquare.invariant '' closure S = hyperbola :=
    ((ModularSquare.jPlane hd).image_closure S).trans ((congrArg closure he).trans closed_hyperbola.closure_eq)
  apply eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨y,⟨hy,hn⟩,_⟩
  have hh : ModularSquare.invariant y ∈ hyperbola := he' ▸ mem_image_of_mem ModularSquare.invariant hy
  exact hn ⟨1,(ModularSquare.regular_iff hd hy 1).mpr (he'.symm ▸ regular_hyperbola hh)⟩

theorem product_atypical_eq_pair (z : Line) :
    system.atypicalBySheaf (smooth poles) (product_monodromy z) (product_level z).domain =
      {point plus,point minus} := by
  rw [system.atypicalBySheaf_eq, system.atypicalByDimension_eq (smooth _) _ (product_level z).domain,
    Variation.chosenCombined,system.chosenImageNumerical_eq,system.imageNumerical_eq_smooth (smooth _),
    numerical_eq_pair,product_singular_empty]
  apply union_eq_left.mpr
  intro Y h
  obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
  exact (h.2 ⟨x,hx,rfl⟩).elim

end
end ZilberPink.Legendre.Reciprocal
