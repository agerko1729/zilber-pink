import ZilberPink.ScottMeridian
import ZilberPink.ScottPlaces

/-!
# A centralizer codimension at each puncture
-/

namespace ZilberPink.Coordinates.AffineLine

open Set Trace RiemannCover RiemannCover.Inertia
noncomputable section

def puncturePlaces (P : Finset ℂ) : Finset Place := insert none (P.image some)

variable {P : Finset ℂ} {x : Space P} {r n : ℕ}
    (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ (planePoint x).val)
    (V : Variation (model P) r) {b : Place} {a d : (model P).Loops x}

include hP hx in
theorem meridian_codim_eq (hb : b ∈ puncturePlaces P)
    (ha : Meridian b (planeLoops x a)) (hd : Meridian b (planeLoops x d)) :
    Scott.codim (V.dyadicPi x (eta _ a)) = Scott.codim (V.dyadicPi x (eta _ d)) := by
  let g : RiemannCover.galoisGroup (planePoint x) := 1
  have hf : b.conjugate (extension g).val = b := by
    rcases Finset.mem_insert.mp hb with rfl | h
    · rfl
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact congrArg some (extends_extension g ⟨p,mem_algebraicClosure_iff.mpr (hP p hp)⟩)
  have he (u v : (model P).Loops x) (hu : Meridian b (planeLoops x u)) (hv : Meridian b (planeLoops x v)) :
      Scott.codim (V.dyadicPi x (eta _ u)) ≤ Scott.codim (V.dyadicPi x (eta _ v)) := by
    obtain ⟨m,_,h⟩ := dyadic_meridian_power V hv
    have H := (meridian_power_and_codim V hP hx g hu (hf.symm ▸ hv) h).2
    simpa only [g,map_one,MulAut.one_apply] using H
  exact le_antisymm (he a d ha hd) (he d a hd ha)

theorem circuit_places (A : MeridianCircuit (planePoint x) n) :
    Finset.univ.image A.place = puncturePlaces P := by
  apply Finset.coe_injective
  simpa only [Finset.coe_image,Finset.coe_univ,image_univ,puncturePlaces,Finset.coe_insert] using A.places

end
end ZilberPink.Coordinates.AffineLine
