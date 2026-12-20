import ZilberPink.PointSeparatorLine
import ZilberPink.SmoothIntrinsicHeight
import ZilberPink.DetectorFormats
import ZilberPink.FlagOrbitDerivative
import ZilberPink.ProductOrbitDrop

/-!
# A bounded tensor at the point suffices

The tensor line need only have smaller stabilizer dimension than
the generic group on the input. It need not detect the point group.
Its format is chosen from a fixed list depending on the rank and
the Hodge indices. The bound refers to its self-pairing.
-/

namespace ZilberPink.Coordinates.PointSeparator

open Set Tensor Module
noncomputable section
variable {S : ModelObj} {r : ℕ} (V : Variation S.M r)

def HasSeparator (Y : Subvariety S.X) (H : ℝ) (x : S.X) : Prop :=
  ∃ (m k : ℕ) (v : Word r m k → ℂ), (m,k) ∈ V.detectorFormats ∧
    IntegralVec v ∧ v ≠ 0 ∧ hodgeTorus V.weight V.label (V.H x x) ⊆ stabilizer v ∧
    finrank ℂ (directions v) < V.data.g Y ∧ (pair m k (V.Q x) v v).re ≤ H

theorem drop_group {Y Z : Subvariety S.X} (hz : Z ≤ Y) (ht : V.data.e Z < V.data.e Y) :
    V.data.g Z < V.data.g Y := by
  refine lt_of_le_of_ne (V.group_mono hz) fun he => ?_
  have h := V.domain_eq_smooth S.smooth hz he
  have hd := (sdim_strictMono S.smooth.1).monotone hz
  simp only [Variation.source_defect_sdim] at ht
  omega

theorem of_detector {Y Z : Subvariety S.X} {H : ℝ} {x : S.X}
    (hx : x ∈ (Z : Set S.X)) (hz : V.data.g Z < V.data.g Y)
    (h : Z ∈ V.detectorsBelow H) : HasSeparator V Y H x := by
  obtain ⟨y,hy,hg,i,hi,D,hf,hb⟩ := h
  have hu := V.subset_transported_of_max_smooth S.smooth hy hi hg hx
  obtain ⟨e,he,hQ,he'⟩ := (V.mem_transported_iff (V.covers x)).mp hu
  let v := D.vector e
  have heq (T : Mat r) : e.act T ∈ V.markedGroup i y ↔ T ∈ stabilizer v := by
    rw [D.detects,e.det_act]
    simp only [D.scalar_iff e,stabilizer,mem_setOf_eq,v]
  have hv : IntegralVec v := D.integral_vector e he
  have hn : v ≠ 0 := D.vector_ne e
  let hG := rational_stabilizer hv hn
  have hl : finrank ℂ (lieSpace hG) ≤ finrank ℂ (lieSpace (V.markedGroup_rational hi)) := by
    have ha : MapsTo e.act (stabilizer v) (V.markedGroup i y) := fun T ht => (heq T).mpr ht
    rw [← groupRank_eq_finrank,← groupRank_eq_finrank]
    exact maxRank_mono (fun _ hk => e.independentMod_map (e.maps_lie ha)
      (by rintro _ rfl; simp [RationalChange.act]) hk)
  have hr : finrank ℂ (lieSpace (V.markedGroup_rational hi)) = V.data.g Z := (V.chart_finrank hi).symm.trans hg
  have hd : directions v = lieSpace hG := directions_eq hG (detector hv hn)
  refine ⟨D.m,D.k,v,hf,hv,hn,fun T ht => (heq T).mp (he' (torus_le_pointGroup _ _ _ ht)),?_,?_⟩
  · rw [hd]; exact hl.trans_lt (hr.trans_lt hz)
  rw [pair_of_copy (show v ∈ copies (V.Q i) (V.Q x) D.v from ⟨e,he,hQ,rfl⟩)]
  exact hb

private theorem locus_eq {m k : ℕ} {v : Word r m k → ℂ} (hi : IntegralVec v) (hn : v ≠ 0)
    {x : S.X} (ht : hodgeTorus V.weight V.label (V.H x x) ⊆ stabilizer v) :
    V.transported x (stabilizer v) = V.orbitLocus x v := by
  let D := detector hi hn
  have he (j y : S.X) (hy : y ∈ V.patch j) (e : RationalChange r) (he : e.integral) :=
    D.containment_iff e he (rational_stabilizer hi hn) (V.polarized x x (V.covers x)).basis ht (V.polarized j y hy)
  ext y
  constructor
  · rintro ⟨j,hj,e,hI,hQ,hv⟩
    exact ⟨j,hj,D.vector e,⟨e,hI,hQ,rfl⟩,(he j y hj e hI).mp hv⟩
  rintro ⟨j,hj,_,⟨e,hI,hQ,rfl⟩,hv⟩
  exact ⟨j,hj,e,hI,hQ,(he j y hj e hI).mpr hv⟩

theorem nonDense (Y : Subvariety S.X) (H : ℝ) :
    ∃ D : Set S.X, IsClosed D ∧ ¬(Y : Set S.X) ⊆ D ∧ ∀ x, HasSeparator V Y H x → x ∈ D := by
  obtain ⟨K,hK⟩ := exists_nat_ge H
  let W := ⋃ t ∈ V.detectorFormats, V.boundedOrbits t.1 t.2 K
  let D := {A ∈ W | ∀ x ∈ A, V.dimPointLie x < V.data.g Y}
  have hb (m k) := (V.tensorVariation m k).hasBoundedComponents S.smooth rfl
  have hf : W.Finite := V.detectorFormats.finite_toSet.biUnion fun t _ => V.finite_boundedOrbits (hb _ _) K
  have hd : D.Finite := hf.subset fun _ h => h.1
  refine ⟨⋃₀ D,?_,?_,?_⟩
  · rw [sUnion_eq_biUnion]
    refine hd.isClosed_biUnion fun A hA => ?_
    obtain ⟨t,_,ha⟩ := mem_iUnion₂.mp hA.1
    exact V.isClosed_of_boundedOrbits (hb _ _) ha
  · obtain ⟨y,hy,he⟩ := (V.group_isGreatest Y).1
    intro h
    obtain ⟨A,hA,hy'⟩ := h hy
    exact (hA.2 y hy').ne he
  rintro x ⟨m,k,v,hf',hi,hn,ht,hl,hbound⟩
  let p := detector hi hn
  let G := rational_stabilizer hi hn
  have hp : Twist.Supported V.weight v := Twist.supported_of_balanced (V.polarized x x (V.covers x)).basis
    (p.balanced_of_torus (V.polarized x x (V.covers x)) ht)
  have he : directions v = lieSpace G := directions_eq G p
  rw [he] at hl
  let A := V.transported x (stabilizer v)
  have hm : A ∈ V.boundedOrbits m k K := by
    refine ⟨x,v,hi,hp,?_,locus_eq V hi hn ht⟩
    rw [Twist.pairing_proj (V.Q x) hp]
    exact hbound.trans hK
  exact ⟨A,⟨mem_iUnion₂.mpr ⟨(m,k),hf',hm⟩,fun y hy => (V.transported_rank G hy).trans_lt hl⟩,
    V.mem_transported (V.covers x) (pointGroup_le _ _ _ G ht)⟩

end
end ZilberPink.Coordinates.PointSeparator
