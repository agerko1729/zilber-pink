import ZilberPink.BKUAnchorRelative

/-!
# Fiber optima with the smallest possible change of defect
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel OwnEnvelope

variable {A B : ModelObj} {r s : ℕ} (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (he : ∀ σ t, f (ha.act σ t) = hb.act σ (f t))
    {W : Variation A.M r} {V : Variation B.M s} (h : W.LocalHodgeRepresentation (V.pullback hf))
    {C : Set A.X} {t : B.X} {Z : Subvariety A.X}

include hf he in
theorem belongs (hc : Chow.DefinedOverAlgebraics A.M.chow C)
    (hz : (Z : Set A.X) ⊆ C ∩ f ⁻¹' {t}) :
    ha.envelope Z ∈ A.M.arithmeticInside (C ∩ f ⁻¹' (hb.envelope (ZilberPink.point t) : Set B.X)) := by
  have hh := hf.imageClosure_envelope ha hb he Z
  rw [image_point (A:=A) (B:=B) hf (Z:=Z) (t:=t) (fun _ hx => (hz hx).2)] at hh
  refine ⟨fun x hx => ⟨A.M.arithmeticClosure_minimal hc (hz.trans inter_subset_left) hx,?_⟩,
    ha.envelope_defined Z⟩
  rw [←hh]
  exact subset_closure ⟨x,hx,rfl⟩

variable (hc : Chow.DefinedOverAlgebraics A.M.chow C)
    (hz : Z ∈ optima W.data.e (inside (C ∩ f ⁻¹' {t})))

include he h hc hz in
theorem lower_bound : excess hb V t ≤ W.data.e (ha.envelope Z) - W.data.e Z := by
  have ht := (competitor ha hb hf he h hz (belongs ha hb hf he hc hz.1) (ha.le_envelope Z)).1
  omega

include he h hc hz in
theorem minimum (hle : W.data.e (ha.envelope Z) - W.data.e Z ≤ excess hb V t) :
    ha.envelope Z ∈ optima W.data.e (A.M.arithmeticInside (C ∩ f ⁻¹' (hb.envelope (ZilberPink.point t) : Set B.X))) ∧
    Z ∈ maximalMembers (inside (fiberIn f (ha.envelope Z) t)) ∧
    sdim (ha.envelope Z) = sdim Z + sdim (hb.envelope (ZilberPink.point t)) ∧
    W.envelopeGain ha Z = V.envelopeGain hb (ZilberPink.point t) := by
  have hm := belongs ha hb hf he hc hz.1
  obtain ⟨hl,hh⟩ := competitor ha hb hf he h hz hm (ha.le_envelope Z)
  obtain ⟨hZ,hd,_⟩ := hh (by omega)
  refine ⟨⟨hm,?_⟩,hZ,hd,?_⟩
  · intro T hT hlt
    by_contra! hn
    have ht := (competitor ha hb hf he h hz hT ((ha.le_envelope Z).trans hlt.le)).2 (by omega)
    exact hlt.ne ht.2.2.symm
  unfold Variation.envelopeGain
  rw [V.domain_point]
  unfold excess at hl hle
  simp only [Variation.source_defect_sdim] at hl hle
  omega

include he h hc in
/-- Only arithmetic competitors on the indicated preimage are needed. -/
theorem finite_minimum
    (hp : (optima W.data.e (A.M.arithmeticInside (C ∩ f ⁻¹' (hb.envelope (ZilberPink.point t) : Set B.X)))).Finite) :
    {T ∈ optima W.data.e (inside (C ∩ f ⁻¹' {t})) |
      W.data.e (ha.envelope T) - W.data.e T ≤ excess hb V t}.Finite := by
  letI := A.M.noetherian
  refine (hp.biUnion fun T _ => finite_maximalMembers_inside (hf.closed_fiberIn T t)).subset ?_
  intro T hT
  obtain ⟨hr,hs,_⟩ := minimum ha hb hf he h hc hT.1 hT.2
  exact mem_iUnion₂.mpr ⟨ha.envelope T,hr,hs⟩

end
end ZilberPink.Coordinates.RelativeExcess
