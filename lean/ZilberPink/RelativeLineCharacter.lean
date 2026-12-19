import ZilberPink.RelativeLineTransport
import ZilberPink.RelativeLineMatrices
import ZilberPink.PropagationConjugation
import ZilberPink.CharacterVariation

/-!
# The variation realizing the propagated label

At the marked parameter the plane is identified by the
identity on complex coordinates. The direct image therefore
gives a variation with the required integral character.
-/

namespace ZilberPink.Coordinates.RelativeLine.Diagram

open ProjectiveModel Energy.Characters AffineLine
noncomputable section

variable {A : ModelObj} {R : A.M.LineRestriction} {x : R.curve.C.X} {D : FaithfulSpread A (R.curve.f x)}
  (H : Diagram R x D.toPointedSpread) {r : ℕ} (V : Variation A.M r)

theorem exists_variation :
    let X := H.family.X (H.E.T.M.point H.E.b)
    ∃ W : Variation (model X.P) (R.q*r), W.data.p (whole (Space X.P)) = (R.variation V).data.p (whole (Space R.curve.P)) ∧
      ∀ a, W.loopMatrices (classicalLine X.P) X.w a = (((R.transport x D H).ρ V) a).map (Int.castRingHom ℂ) :=
  exists_marked_matrices (R.variation V) (R.curve.proj.f x) H.fiberPlane _ H.plane_center H.punctures_center (fun _ => rfl)

theorem realizes_label :
    let X := H.family.X (H.E.T.M.point H.E.b)
    ∃ W : Variation (model X.P) (R.q*r), W.data.p (whole (Space X.P)) = (R.variation V).data.p (whole (Space R.curve.P)) ∧
      Realizes (X := X) ((R.transport x D H).label V).label (W.loopMatrices (classicalLine X.P) X.w) := by
  obtain ⟨W,hp,hm⟩ := H.exists_variation V
  refine ⟨W,hp,semi_loops _ W,fun a => ?_⟩
  rw [hm]
  exact (AddMonoidHom.map_trace (Int.castRingHom ℂ) (((R.transport x D H).ρ V) a)).symm

theorem positive_label (hp : 0 < (R.variation V).data.p (whole (Space R.curve.P))) :
    Positive (H.family.X (H.E.T.M.point H.E.b)) (R.q*r) ((R.transport x D H).label V).label := by
  obtain ⟨W,he,hW⟩ := H.realizes_label V
  exact ⟨_,hW,whole_energy_nonempty W _,(whole_positive_iff_period W _).mpr (he.symm ▸ hp)⟩

end
end ZilberPink.Coordinates.RelativeLine.Diagram
