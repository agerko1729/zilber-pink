import ZilberPink.IntegralSheafSections
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# An integral basis of sections at every stalk of an open set
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace LatticeSheaf

variable {B : TopCat.{0}} {r : ℕ}

variable (S : B.Presheaf AddCommGrpCat.{0})

/-- The columns are genuine sections. Their germs form an integral
basis at each point of the open, even if the open is disconnected. -/
structure Marking (r : ℕ) (U : Opens B) where
  basisSections : Fiber r →+ S.obj (op U)
  bijective : ∀ (x : B) (hx : x ∈ U), Bijective (fun v => S.germ U x hx (basisSections v))

theorem eventually_germ_eq {U V : Opens B} {x : B} (hx : x ∈ U) (hy : x ∈ V)
    {s : S.obj (op U)} {t : S.obj (op V)} (he : S.germ U x hx s = S.germ V x hy t) :
    ∀ᶠ y in 𝓝 x, ∀ hu : y ∈ U, ∀ hv : y ∈ V, S.germ U y hu s = S.germ V y hv t := by
  obtain ⟨W,hw,i,j,h⟩ := S.germ_eq x hx hy s t he
  filter_upwards [W.isOpen.mem_nhds hw] with y h' _ _
  rw [← S.germ_res_apply i y h',h,S.germ_res_apply]

namespace Marking

variable {S} {U V : Opens B} (P : Marking S r U) (Q : Marking S r V) {x : B}

def fiber (hx : x ∈ U) : Fiber r ≃ₗ[ℤ] S.stalk x :=
  LinearEquiv.ofBijective ((S.germ U x hx).hom.comp P.basisSections).toIntLinearMap (P.bijective x hx)

theorem fiber_eq (hx : x ∈ U) (v : Fiber r) : P.fiber hx v = S.germ U x hx (P.basisSections v) := rfl

/-- In a marking, every section has locally constant coefficients. -/
theorem locally_constant (hx : x ∈ U) (hy : x ∈ V) (s : S.obj (op V)) :
    ∀ᶠ y in 𝓝 x, ∀ hu : y ∈ U, ∀ hv : y ∈ V,
      (P.fiber hu).symm (S.germ V y hv s) = (P.fiber hx).symm (S.germ V x hy s) := by
  let v := (P.fiber hx).symm (S.germ V x hy s)
  have he : S.germ U x hx (P.basisSections v) = S.germ V x hy s := (P.fiber hx).apply_symm_apply _
  exact (eventually_germ_eq S hx hy he).mono fun y h hu hv =>
    (P.fiber hu).injective (((P.fiber hu).apply_symm_apply _).trans (h hu hv).symm)

end Marking

end LatticeSheaf
end
end ZilberPink.Coordinates
