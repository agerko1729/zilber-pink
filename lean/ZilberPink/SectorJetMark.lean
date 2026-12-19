import ZilberPink.MeasuredSectorVolume

/-!
# Generic dimension and the constants in a measurement
-/

namespace ZilberPink.Coordinates.Jets

open DyadicOrbit

variable {r t d n : ℕ} {G : Set (Mat r)} {a : Fin r → ℤ} {B : Mat r}
    {φ : Vec t → Mat r} {b : PolynomialBasis G d} {e : PolynomialGauge G d} {k C C' η : ℝ}

theorem HasMeasuredBands.mono_constant (h : HasMeasuredBands G a B φ d n b e k C η) (hc : C ≤ C') :
    HasMeasuredBands G a B φ d n b e k C' η := by
  obtain ⟨Γ,g,τ,hq,s,m,a',c,j,S,M,L,endpt,original,top,hL,hL',hs,hp,hsize,hgrade,htop,htarget⟩ := h
  letI := g
  refine ⟨Γ,g,τ,hq,s,m,a',c,j,S,M,L,endpt,original,top,hL,hL',hs,hp,hsize,hgrade,htop,fun i => (htarget i).trans ?_⟩
  unfold flagSize
  have hh := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg d)
  have hk := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hL')
  linarith only [hh,hk]

end ZilberPink.Coordinates.Jets

namespace ZilberPink.Coordinates.Variation.GenericMark

open Module

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {Y : Subvariety X}

theorem lie_dimension (s : V.GenericMark z Y) : finrank ℂ (lieSpace s.rational) = V.data.g Y := by
  have he : s.e.act '' V.markedGroup s.x s.x = s.group :=
    s.e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
  have hi := V.covers s.x
  have hd := (s.e.image_eq_iff_finrank_eq (V.markedGroup_rational hi) s.polarized.basis he.le).mp he
  exact hd.symm.trans ((V.chart_finrank hi).symm.trans s.generic)

end ZilberPink.Coordinates.Variation.GenericMark
