import ZilberPink.BBTSquareFactor
import ZilberPink.PeriodSquareRank
import ZilberPink.BBTLegendreFull
import ZilberPink.AffinePrincipalDimension

/-!
# The whole ordered Legendre square at product modular level
-/

namespace ZilberPink.Legendre.PeriodSquare

open Coordinates Function Set AffineLine
open ModularSquare (Target into unitPolynomial planeCoord)
noncomputable section

theorem product_monodromy (z : Plane) : pair.monodromyGroup z ≤ ModularSquare.level :=
  ModularSquare.monodromy_le_level A B z

theorem product_level (z : Plane) : pair.ArithmeticLevel smooth_plane z ModularSquare.level :=
  ModularSquare.arithmetic_level A B smooth_plane z domain

theorem regular_jPlane : M.RegularInCharts Target (into ∘ ModularSquare.values A B) :=
  ModularSquare.regular_values (L.regular_fst L) (L.regular_snd L)

def planeFactor (z : Plane) : pair.AlgebraicPeriodFactor smooth_plane (product_monodromy z) Target :=
  ModularSquare.factor A B smooth_plane domain z regular_jPlane

theorem surjective_factor (z : Plane) : Surjective (planeFactor z).f := by
  intro y
  obtain ⟨v,hv,he⟩ := ModularSquare.exists_jPair (planeCoord (Target.point y))
  let f (i : Fin 2) : Space twice := of (v i) (by simp [twice,(hv i).1,(hv i).2])
  let x : Plane := ⟨f 0,f 1⟩
  have hx : ModularSquare.values A B x = ModularSquare.jPair v := by
    funext i
    fin_cases i <;> rfl
  refine ⟨x,?_⟩
  change into (ModularSquare.values A B x) = y
  rw [hx,he]
  exact congrArg Target.value (planeCoord.symm_apply_apply (Target.point y))

theorem product_atypical_empty (z : Plane) :
    pair.atypicalBySheaf smooth_plane (product_monodromy z) (product_level z).domain = ∅ := by
  let J := AffinePrincipal.obj unitPolynomial one_ne_zero
  letI : IrreducibleSpace (AffinePrincipal.part unitPolynomial) := (inferInstance : IrreducibleSpace J.X)
  rw [(planeFactor z).atypical_eq (product_level z).domain (surjective_factor z).denseRange]
  exact (planeFactor z).algebraicAtypical_empty_of_smooth_full (product_level z).domain J.smooth
    ((AffinePrincipal.dimension unitPolynomial one_ne_zero).trans domain.symm)

theorem factor_atypical_empty (z : Plane) : (planeFactor z).imageAtypical = ∅ :=
  ((planeFactor z).imageAtypical_eq (product_level z).domain).trans (product_atypical_empty z)

end
end ZilberPink.Legendre.PeriodSquare
