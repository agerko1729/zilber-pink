import ZilberPink.RelativeLineTransport
import ZilberPink.RelativeLineLoops
import ZilberPink.AAHOrder
import ZilberPink.YPLine
import ZilberPink.PropagationConjugation
import ZilberPink.CharacterVariation

/-!
# The variation realizing the propagated label

At the marked parameter the plane is identified by the
identity on complex coordinates. The direct image therefore
gives a variation with the required integral character.
-/

/-!
## Recovering the integral representation on a marked plane

A based identification that keeps the complex coordinate
identifies the loop matrices themselves, and the variation
on the marked fiber keeps its period rank.
-/

namespace ZilberPink.Coordinates.AffineLine

open PathCover Function
noncomputable section

variable {P Q : Finset ℂ} {r : ℕ} (V : Variation (model P) r) (x : Space P)

theorem exists_marked_matrices (e : (model P).Points ≃ₜ punctured Q) (w : punctured Q)
    (hc : e ((model P).point x) = w) (hP : Q = P) (he : ∀ t, (e t).val = coord ((model P).value t)) :
    ∃ W : Variation (model Q) r, W.data.p (whole (Space Q)) = V.data.p (whole (Space P)) ∧
      ∀ a, W.loopMatrices (classicalLine Q) w a =
        (V.integerPiMatrices x ((basedEquiv e hc).symm a)).map (Int.castRingHom ℂ) := by
  subst Q
  have hh : e = (classicalLine P).symm := Homeomorph.ext fun t => Subtype.ext (he t)
  subst e
  subst w
  refine ⟨V,rfl,?_⟩
  let z := (model P).point x
  let f := classicalLine P
  let m := basedEquiv f.symm (show f.symm z = f.symm z from rfl)
  intro a
  change V.loopMatrices f (f.symm z) a = (V.integerPiMatrices x (m.symm a)).map (Int.castRingHom ℂ)
  obtain ⟨b,rfl⟩ := m.surjective a
  rw [m.symm_apply_apply,V.integerPiMatrices_cast]
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = b at hγ
  subst b
  let u : C((model P).Points,punctured P) := ⟨f.symm,f.symm.continuous⟩
  change V.loopMatrices f (f.symm z)
      (FundamentalGroup.mapOfEq u rfl (.fromPath (Path.Homotopic.Quotient.mk γ))) = _
  rw [FundamentalGroup.mapOfEq_apply,V.loopMatrices_path]
  rfl

end
end ZilberPink.Coordinates.AffineLine

/-! ## Realizing the propagated label -/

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
