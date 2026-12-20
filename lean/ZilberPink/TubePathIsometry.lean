import ZilberPink.LowFamilyLift

/-!
# Preservation of the marked polarization by the closure of vertical monodromy
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open Arithmetic Trace AffineLine
variable (x : B) (V : Variation (model (D.X x).P) r)

theorem rational_loop (u : (D.X x).G) :
    (D.rationalVertical x V ((D.splitExact x).kernelEquiv u)).map (algebraMap ℚ ℂ) = V.loopMatrices (classicalLine _) (D.X x).w u := by
  change ((D.integralFiber x V ((D.splitExact x).kernelEquiv.symm ((D.splitExact x).kernelEquiv u))).map
    (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = _
  have ht := ClosedFamily.cast_classical V u
  change (D.integralFiber x V u).map (Int.castRingHom ℂ) = _ at ht
  rw [MulEquiv.symm_apply_apply,← ht]
  ext i j
  exact map_intCast (algebraMap ℚ ℂ) _

theorem isometry_of_closure {T : Square ℚ r} (h : InClosure ℚ (range (D.rationalVertical x V)) T) :
    ∀ v u, pairing (V.Q (ClosedFamily.mark (D.X x).w)) ((T.map (algebraMap ℚ ℂ)).mulVec v) ((T.map (algebraMap ℚ ℂ)).mulVec u) =
      pairing (V.Q (ClosedFamily.mark (D.X x).w)) v u := by
  have hi : T.transpose * V.Q (ClosedFamily.mark (D.X x).w) * T = V.Q (ClosedFamily.mark (D.X x).w) := by
    apply h.isometry
    rintro _ ⟨g,rfl⟩
    obtain ⟨a,rfl⟩ := (D.splitExact x).kernelEquiv.surjective g
    apply Matrix.map_injective (f := algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
    dsimp only
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,D.rational_loop]
    apply (pairing_isometry_iff _ _ _).mp
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
    subst a
    exact V.transportChange_isometry (γ.map (classicalLine _).continuous)
  apply (pairing_isometry_iff _ _ _).mpr
  rw [← Matrix.transpose_map,← Matrix.map_mul,← Matrix.map_mul,hi]

end Family
end
end ZilberPink.Energy.Characters
