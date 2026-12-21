import ZilberPink.BKUCoupledAdjoint
import ZilberPink.BKUCoupledCoordinates
import ZilberPink.BKUSupportRank

/-!
# Detection of the shared Lie directions by a compressed adjoint
-/

namespace ZilberPink.Coordinates.CoupledLie.Adjoint

open Set Function Matrix
noncomputable section

variable {A : ModelObj} {r n : ℕ} {V : Variation A.M r} {W : Variation A.M n}
    {x : A.X} {E : IntegralEmbedding (r*r) n} (h : Adjoint V W x E)
include h

theorem antisymm (v w : Vec n) :
    (E.ad (E.basisMap v)).mulVec w = -(E.ad (E.basisMap w)).mulVec v := by
  have ha (a b : Vec n) : E.basisMap ((E.ad (E.basisMap a)).mulVec b) =
      E.basisMap a * E.basisMap b - E.basisMap b * E.basisMap a :=
    IntegralEmbedding.ad_mulVec h.space (fun _ hu => (V.rational_algebraicMonodromy x).commutator_mem_lie
      (IntegralEmbedding.basisMap_mem h.space a) hu) b
  apply E.basisMap_injective
  rw [map_neg,ha,ha,neg_sub]

variable {P : Mat n} (hp : P * P = P) (hc : ∀ T ∈ W.genericGroup x, Commute P T)
include hp hc

theorem sandwich_eq {X : Mat r} (hx : X ∈ part E P) : sandwich P P (E.ad X) = E.ad X := by
  obtain ⟨u,⟨v,rfl⟩,rfl⟩ := hx
  have hh (w : Vec n) : Commute P (E.ad (E.basisMap w)) :=
    Fuchsian.CurveSymmetry.commute_lie hc (h.maps_lie (IntegralEmbedding.basisMap_mem h.space w))
  let a := P.mulVec v
  have ha : P.mulVec a = a := by rw [show a = P.mulVec v from rfl,mulVec_mulVec,hp]
  have he : P * E.ad (E.basisMap a) = E.ad (E.basisMap a) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro w
    rw [←mulVec_mulVec,h.antisymm a w,mulVec_neg,mulVec_mulVec,(hh w).eq,←mulVec_mulVec,ha]
  change P * E.ad (E.basisMap a) * P = _
  rw [he,←(hh a).eq,he]
  rfl

theorem rank_le_projected :
    Filtered.rank (parabolicSpace V.label (V.H x x)) (part E P) ≤
      Filtered.rank (parabolicSpace W.label (W.H x x))
        ((lieSpace (W.rational_genericGroup A.smooth x)).map (sandwich P P)) := by
  have hr := Filtered.rank_map_of_iff E.ad (parabolicSpace V.label (V.H x x))
    (parabolicSpace W.label (W.H x x)) (part E P) (by
      rintro _ ⟨v,_,rfl⟩
      exact h.parabolic_iff v)
  rw [←hr]
  apply Filtered.rank_mono
  rintro _ ⟨X,hX,rfl⟩
  have ht : X ∈ lieSpace (V.rational_algebraicMonodromy x) := by
    obtain ⟨v,_,rfl⟩ := hX
    exact IntegralEmbedding.basisMap_mem h.space v
  exact ⟨E.ad X,h.maps_lie ht,h.sandwich_eq hp hc hX⟩

end
end ZilberPink.Coordinates.CoupledLie.Adjoint
