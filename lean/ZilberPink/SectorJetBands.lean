import ZilberPink.SectorJetScale
import ZilberPink.MeasuredSectorVolume
import ZilberPink.SectorJetOrbit
import ZilberPink.SectorJetConnection

/-!
# A common sector for the bands and the volume estimate

Only one positive defining degree at order one requires
a polynomial upper bound on the band scale. The depth
exponent and the band constants apply at every degree
and order. No analytic comparison germ is required at
an index without a drop in orbit rank.
-/

/-!
## Generic dimension and the constants in a measurement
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

/-! ## Choosing a common sector -/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

namespace SectorJetData

variable {V} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X}
    (E : V.SectorJetData I u g Z) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)

open Jets

variable {x : X} {j : ℕ} {K : Type} [TopologicalSpace K] [CompactSpace K] (S : HolomorphicSector M x K j)

def SectorBands : Prop :=
  ∃ (C η : ℝ) (c m : ℕ), (Jets.radius V.label:ℝ) ≤ C ∧ 0 < η ∧
    ∀ l n : ℕ, 0 < l → 0 < n → ∃ k : ℕ → ℝ, Tendsto k (I : Filter ℕ) atTop ∧
    ∀ᶠ a in (I : Filter ℕ),
      let height := l = equationDegree V.weight V.label ∧ n = 1
      let drop := V.data.a (Z a) < V.data.a (E.B.Y a)
      (height → k a ≤ (u a:ℝ)^c) ∧
      (height ∨ drop → ∃ (s : V.GenericMark x (E.B.Y a)) (p : K) (v : Vec j) (y : X)
        (γ : Path (M.point y) (M.point x)) (φ : Vec (Locus.dimension E.N.s) → Mat r),
        S.lift (p,v) = ⟨M.point y,.mk γ.symm⟩ ∧ (∀ i, 1 ≤ (v i).im) ∧ 1+‖v‖ ≤ (k a)^m ∧
        (drop → ∃ J : E.Germ a, J.G = s.group ∧ J.φ = φ) ∧
        ∃ (B : PolynomialBasis s.group l) (e : PolynomialGauge s.group l),
          Submodule.span ℤ (Set.range B) = integralPolynomials s.group l ∧
          QuotientGauge V.weight V.label (V.Q x) (V.transportedFrame γ).val e ∧
          HasMeasuredBands s.group V.label (V.transportedFrame γ).val φ l n B e (k a) C η)

variable {S}

theorem measurements_of_sectorBands (hs : M.Smooth) (h : E.SectorBands S) :
    E.Measured ∧ V.HasSectorVolumeBand I u E.B.Y := by
  obtain ⟨C,η,c,m,hC,hη,h⟩ := h
  constructor
  · obtain ⟨L,D,_,hD⟩ := V.sector_gauge hs S m
    let C' := max (D:ℝ) C
    refine ⟨C',η,hC.trans (le_max_right _ _),hη,fun l n hl hn => ?_⟩
    obtain ⟨k,hk,h⟩ := h l n hl hn
    filter_upwards [h,hk.eventually (eventually_gt_atTop (max 1 (L:ℝ)))] with a h hk hd
    obtain ⟨s,p,v,y,γ,φ,hp,hi,hm,hj,hb⟩ := h.2 (.inr hd)
    obtain ⟨J,hG,rfl⟩ := hj hd
    have hf : finrank ℂ (lieSpace J.rational) = V.data.g (E.B.Y a) := by
      have he : lieSpace J.rational = lieSpace s.rational := SetLike.coe_injective (congrArg lie hG)
      rw [he]
      exact s.lie_dimension
    rw [← hG] at hb
    obtain ⟨B,e,hB,he,hb⟩ := hb
    have hk' := (le_max_left _ _).trans_lt hk
    have hL := (le_max_right _ _).trans hk.le
    have hg := hD _ hL p v hi hm y γ hp J.G J.rational.one_mem l e he
    refine ⟨J,(V.transportedFrame γ).val,B,e,k a,hf,(V.transportedFrame γ).property,hk',hB,?_,
      hb.mono_constant (le_max_right _ _)⟩
    apply (hg.mono ?_).1
    exact Real.rpow_le_rpow_of_exponent_le hk'.le (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  let l := equationDegree V.weight V.label
  obtain ⟨k,hk,h⟩ := h l 1 (equationDegree_pos _ _) zero_lt_one
  refine ⟨x,K,inferInstance,inferInstance,j,S,C,c,m,k,hC,hk,?_⟩
  filter_upwards [h] with a h
  obtain ⟨s,p,v,y,γ,φ,hp,hi,hm,_,B,e,hB,he,hb⟩ := h.2 (.inl ⟨rfl,rfl⟩)
  exact ⟨h.1 ⟨rfl,rfl⟩,s,p,v,y,γ,B,e,_,φ,η,hp,hi,hm,hη.le,hB,he,hb⟩

theorem measuredJets_of_sectorBands (hs : M.Smooth) (hg : 0 ≤ g) {e m : ℕ} (he : 0 < e)
    (hu : ∀ᶠ a in (I : Filter ℕ), V.bandScale (Z a) ≤ u a ∧ u a ≤ V.bandScale (Z a)^e)
    (h : E.SectorBands S) {x' : X} {K' : Type} [TopologicalSpace K'] [CompactSpace K'] {j' : ℕ}
    {S' : HolomorphicSector M x' K' j'} (hS : E.InSector S' m) : V.HasMeasuredSectorJets I Z :=
  ⟨u,g,e,hg,he,hu,E,x',K',inferInstance,inferInstance,j',S',m,hS,E.measurements_of_sectorBands hs h⟩

end SectorJetData
end
end ZilberPink.Coordinates.Variation
