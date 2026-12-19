import ZilberPink.RelativeLineDiagram
import ZilberPink.CharacterTubeExact
import ZilberPink.YPLine

/-!
# The tube of the moving marked planes

The new section determines the moving basepoint. The
marked fiber recovers the original projection to the
punctured plane without changing its complex coordinate.
-/

namespace ZilberPink.Coordinates.RelativeLine

open Set Function ProjectiveModel Energy.Characters
noncomputable section

variable {A : ModelObj} {ha : A.M.StableOverAlgebraics}

def Site.value (u : Site ha) : C(A.M.Points,ℂ) :=
  ⟨fun t => AffineLine.coord (u.f (A.M.value t)),
    continuous_subtype_val.comp ((AffineLine.classicalLine ∅).symm.continuous.comp u.regular.onPoints.continuous)⟩

namespace Diagram

variable {R : A.M.LineRestriction} {x : R.curve.C.X} {D : PointedSpread A (R.curve.f x)} (H : Diagram R x D)

def config (j : Fin (R.curve.P.card + 1)) : C(H.E.T.M.Points,ℂ) :=
  (H.u j).value.comp H.E.regular_section.onPoints

theorem injective_config (b : H.E.T.M.Points) : Injective (fun j => H.config j b) :=
  AffineLine.coord_injective.comp (H.distinct (H.E.s (H.E.T.M.value b)))

def site (b : H.E.T.M.Points) : Fin R.curve.P.card ↪ ℂ :=
  ⟨fun j => H.config j.succ b,fun _ _ h => Fin.succ_injective _ (H.injective_config b h)⟩

def punctures (b : H.E.T.M.Points) : Finset ℂ := Finset.univ.image (H.site b)

theorem range_site (b : H.E.T.M.Points) : range (H.site b) = (H.punctures b : Set ℂ) := by
  simp [punctures]

theorem avoids (t : H.E.S.M.Points) : (H.u 0).value t ∉ H.punctures (H.E.regular.onPoints t) := by
  intro h
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
  have hu : (H.u j.succ).f (H.E.S.M.value t) = (H.u 0).f (H.E.S.M.value t) :=
    (H.site_eq j _).trans (AffineLine.coord_injective he)
  exact j.succ_ne_zero (H.distinct _ hu)

def family : Family H.E.T.M.Points R.curve.P.card where
  X b := ⟨H.punctures b,⟨H.config 0 b,by
    intro h
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp h
    exact j.succ_ne_zero (H.injective_config b he)⟩⟩
  basepoint := (H.config 0).continuous
  sites := H.site
  cover := H.range_site
  branch _ b := H.site b
  center _ := rfl
  local_branch _ := Filter.Eventually.of_forall fun b =>
    ⟨(continuous_pi fun j : Fin R.curve.P.card => (H.config j.succ).continuous).continuousAt,H.range_site b⟩

def tube : C(H.E.S.M.Points,H.family.Tube) :=
  ⟨fun t => ⟨(H.E.regular.onPoints t,(H.u 0).value t),H.avoids t⟩,
    (H.E.regular.onPoints.continuous.prodMk (H.u 0).value.continuous).subtype_mk _⟩

theorem tube_section (b : H.E.T.M.Points) :
    H.tube (H.E.regular_section.onPoints b) = H.family.mark b :=
  Subtype.ext (Prod.ext (congrArg H.E.T.M.point (H.E.section_eq (H.E.T.M.value b))) rfl)

theorem tube_center : H.tube (H.E.S.M.point (H.E.i x)) = H.family.mark (H.E.T.M.point H.E.b) := by
  rw [H.E.center]
  exact H.tube_section _

theorem config_center (j : Fin (R.curve.P.card + 1)) :
    H.config j (H.E.T.M.point H.E.b) = AffineLine.coord (coordinates R j x) := by
  change AffineLine.coord ((H.u j).f (H.E.s H.E.b)) = _
  rw [← H.E.center,H.sites]

theorem punctures_center : (H.family.X (H.E.T.M.point H.E.b)).P = R.curve.P := by
  have he (j : Fin R.curve.P.card) : H.site (H.E.T.M.point H.E.b) j = (labels R j).val :=
    H.config_center j.succ
  ext z
  change z ∈ Finset.univ.image (H.site (H.E.T.M.point H.E.b)) ↔ z ∈ R.curve.P
  simp only [Finset.mem_image,Finset.mem_univ,true_and,he]
  exact ⟨fun ⟨j,h⟩ => h ▸ (labels R j).property,fun hz =>
    ⟨(labels R).symm ⟨z,hz⟩,congrArg Subtype.val ((labels R).apply_symm_apply ⟨z,hz⟩)⟩⟩

def fiberPlane : (AffineLine.model R.curve.P).Points ≃ₜ PathCover.punctured (H.family.X (H.E.T.M.point H.E.b)).P :=
  (AffineLine.classicalLine R.curve.P).symm.trans (Homeomorph.setCongr (congrArg PathCover.punctured H.punctures_center.symm))

theorem plane_center :
    H.fiberPlane ((AffineLine.model R.curve.P).point (R.curve.proj.f x)) = (H.family.X (H.E.T.M.point H.E.b)).w :=
  Subtype.ext (H.config_center 0).symm

theorem tube_fiber (t : R.curve.C.M.Points) :
    H.tube (H.E.regular_i.onPoints t) =
      H.family.inclusion (H.E.T.M.point H.E.b) (H.fiberPlane (R.curve.proj.regular.onPoints t)) := by
  have he := congrArg (AffineLine.coord (F := ∅)) (H.sites 0 (R.curve.C.M.value t))
  exact Subtype.ext (Prod.ext (congrArg H.E.T.M.point (H.E.p_i (R.curve.C.M.value t))) he)

end Diagram
end
end ZilberPink.Coordinates.RelativeLine
