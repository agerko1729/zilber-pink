import ZilberPink.ComparisonImagesHeight
import ZilberPink.DyadicIndexMarkers
import ZilberPink.MKAdjoint
import ZilberPink.SmoothOrbit

/-!
# Transferring the arithmetic height test to the endomorphism system

No compactness is needed. Conjugation on endomorphisms carries
each chosen integral marking to an integral marking, and its
derivative compares the two Lie spaces in those markings.
-/

namespace ZilberPink.Coordinates

open EndHodge
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ}

namespace RationalChange

private theorem action_rat (e : RationalChange r) (i j : Fin (r*r)) :
    ∃ d : ℚ, (d:ℂ) = action e.l i j := by
  obtain ⟨x,y,rfl⟩ := exists_index i
  obtain ⟨a,b,rfl⟩ := exists_index j
  obtain ⟨u,hu⟩ := e.l_rat x a
  obtain ⟨v,hv⟩ := e.v_rat b y
  exact ⟨u*v,by rw [Rat.cast_mul,hu,hv,action_index,Matrix.inv_eq_right_inv e.lv]⟩

def endChange (e : RationalChange r) : RationalChange (r*r) where
  l := action e.l
  v := action e.v
  lv := by rw [← action_mul,e.lv,action_one]
  vl := by rw [← action_mul,e.vl,action_one]
  l_rat := e.action_rat
  v_rat := (e⁻¹).action_rat

private theorem action_int (e : RationalChange r) (he : e.integral) (i j : Fin (r*r)) :
    ∃ d : ℤ, (d:ℂ) = action e.l i j := by
  obtain ⟨x,y,rfl⟩ := exists_index i
  obtain ⟨a,b,rfl⟩ := exists_index j
  obtain ⟨u,hu⟩ := he.1 x a
  obtain ⟨v,hv⟩ := he.2 b y
  exact ⟨u*v,by rw [Int.cast_mul,hu,hv,action_index,Matrix.inv_eq_right_inv e.lv]⟩

theorem endChange_integral {e : RationalChange r} (he : e.integral) : e.endChange.integral :=
  ⟨e.action_int he,(e⁻¹).action_int ⟨he.2,he.1⟩⟩

end RationalChange

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {Z : Subvariety X} {z : X}

def GenericMark.endMark (s : V.GenericMark z Z) (hs : M.Smooth) : V.endomorphisms.GenericMark z Z where
  x := s.x
  mem := s.mem
  generic := V.endomorphisms.group_of_max_orbit_smooth hs s.mem
    (V.representation_endomorphisms.max_of_max hs s.mem (V.orbit_of_max_group_smooth hs s.mem s.generic))
  e := s.e.endChange
  integral := RationalChange.endChange_integral s.integral
  isometry := pairing_transport (V.polarized _ _ (V.covers z)).nondegenerate
    (V.polarized _ _ (V.covers s.x)).nondegenerate s.isometry

theorem GenericMark.endMark_frame (s : V.GenericMark z Z) (hs : M.Smooth) :
    (s.endMark hs).frame = action s.frame :=
  (action_mul _ _).symm

theorem endMark_height (V : Variation M r) (hs : M.Smooth) :
    ∃ N : ℕ, ∀ (z : X) (Z : Subvariety X) (s : V.GenericMark z Z), (s.endMark hs).height ≤ (2+s.height)^N := by
  let p := V.endomorphisms.testFormat
  let L := (fderiv ℂ (action (r:=r)) 1).toLinearMap
  obtain ⟨N,hN⟩ := IntegralImages.basisHeight_map L V.weight V.label p.1 p.2
  refine ⟨N,fun z Z s => ?_⟩
  change Tensor.basisHeight 0 (EndHodge.label V.label) (s.endMark hs).frame p.1 p.2 ≤ _
  rw [s.endMark_frame]
  exact hN s.polarized (EndHodge.polarized s.polarized) (EndHodge.map_lieSpace _ _ s.polarized.basis)

theorem PolynomialMarkedHeight.endomorphisms (h : V.PolynomialMarkedHeight) (hs : M.Smooth) :
    V.endomorphisms.PolynomialMarkedHeight := by
  obtain ⟨z,d,hd⟩ := h
  obtain ⟨N,hN⟩ := V.endMark_height hs
  refine ⟨z,(3+d)*N,fun Z hZ => ?_⟩
  obtain ⟨s,h⟩ := hd Z hZ
  refine ⟨s.endMark hs,(hN _ _ s).trans ?_⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have h₁ : 1 ≤ (2+M.chartCost Z)^d := one_le_pow₀ (by omega)
  exact (show 2+s.height ≤ 3*(2+M.chartCost Z)^d by omega).trans (IntegralImages.mul_pow_le (by omega) 3 d)

theorem HasHeightComparison.endomorphisms (h : V.HasHeightComparison) (hs : M.Smooth) :
    V.endomorphisms.HasHeightComparison :=
  V.endomorphisms.hasHeightComparison_iff_marked_height.mpr
    ((V.hasHeightComparison_iff_marked_height.mp h).endomorphisms hs)

end Variation
end
end ZilberPink.Coordinates
