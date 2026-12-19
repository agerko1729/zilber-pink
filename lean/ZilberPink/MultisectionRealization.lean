import ZilberPink.MultisectionGeometry
import ZilberPink.MultisectionInclusion
import ZilberPink.MRCover
import ZilberPink.MRTrace

/-!
# Realizing moving variations on the target of a multisection

Induce on the open, pass to the integral adjoint subsystem
on the span of powers, and extend that system across the
boundary. No filtration or extension on the target is assumed.
-/

namespace ZilberPink.Coordinates.Multisection

open Set Function
noncomputable section

variable {A B : ModelObj} {f : A.X → B.X} {hf : A.M.RegularInCharts B.M f}
    (R : Multisection hf) {r : ℕ} {V : Variation A.M r} (E : V.MonodromySplit A.smooth R.z)
    (h : ∀ g, hf.loops R.z g = 1 → V.piMatrices (A.M.point R.z) g = 1)

include h in
theorem exists_hodge_inclusion :
    ∃ (T : WeightedVariation B.M 0) (X : Matrix (Fin T.r) (Fin E.s) ℂ), Injective X.mulVec ∧
      ∀ g, (T.V.pullback hf).piMatrices (A.M.point R.z) g * X = X * E.moving.variation.piMatrices (A.M.point R.z) g := by
  obtain ⟨s,W,⟨Q⟩⟩ := R.exists_powerProjection V h
  obtain ⟨k,K,hK,⟨D⟩⟩ := W.exists_power_subsystem R.w Q.d
  have hk := PowerProjection.kills_kernel (A := A) (B := R.O) (V := V) (W := W) (z := R.z) (w := R.w) Q D hK
  have hloc := Variation.trivialLocalMonodromy_of_kernel (B := B) (ho := R.isOpen) D.variation R.w hk
  let U := hloc.extension B.smooth
  have he : U.pullback R.incl = D.variation := hloc.restrict_extension B.smooth
  have hj : Surjective (R.incl.loops R.w) := B.M.restrictOpen_loops B.smooth R.isOpen _
  have hu (g : A.M.Loops R.z) (l : R.O.M.Loops R.w) (heq : hf.loops R.z g = R.incl.loops R.w l) :
      (U.pullback hf).piMatrices (A.M.point R.z) g = D.variation.piMatrices (R.O.M.point R.w) l := by
    rw [← he,U.piMatrices_pullback,U.piMatrices_pullback]
    exact congrArg (U.piMatrices (B.M.point (f R.z))) heq
  obtain ⟨X,hi,hX⟩ := PowerProjection.exists_inclusion (B := R.O) (W := W) (w := R.w)
    E (U.pullback hf) Q hj D hK hu
  exact ⟨⟨k,U,rfl⟩,X,hi,hX⟩

include h in
theorem exists_comparison :
    ∃ W : WeightedVariation B.M 0, (W.V.pullback hf).LocalHodgeRepresentation E.moving.variation := by
  obtain ⟨W,X,hi,hX⟩ := R.exists_hodge_inclusion E h
  obtain ⟨J,hJ⟩ := (W.V.pullback hf).exists_loopMap_of_injective E.moving.variation R.z X hi
    (fun γ => hX (.fromPath (Path.Homotopic.Quotient.mk γ)))
  exact ⟨W,E.representation_of_loopMap hJ W.weight⟩

include h in
theorem finiteOptima (hB : B.M.StableOverAlgebraics)
    (ha : ∀ W : WeightedVariation B.M 0, B.ArithmeticJointFinite W) : V.FiniteOptima := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth A.smooth R.z
  obtain ⟨W,hW⟩ := R.exists_comparison D h
  exact D.finiteOptima_iff.mp (A.finiteOptima_plus_of_representation_joint B W D.moving.weighted
    D.fixed.weighted hf hB hW D.zero (ha W))

end
end ZilberPink.Coordinates.Multisection
