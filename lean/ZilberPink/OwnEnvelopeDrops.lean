import ZilberPink.PointExcessThreshold

/-!
# Simultaneous excess on an input and a point's own arithmetic envelope

This test uses the defect of the arithmetic envelope of the
singleton. It does not compare the two orbit rank losses.
-/

namespace ZilberPink.Coordinates.OwnEnvelope

open Set
noncomputable section
variable {B : ModelObj} {r : ℕ} (hb : B.M.StableOverAlgebraics) (V : Variation B.M r)
    (Y : Subvariety B.X)

def excess (x : B.X) : ℤ := V.data.e (hb.envelope (point x)) - V.pointOrbitRank x

def drops (k : ℤ) : Set B.X :=
  {x ∈ (Y : Set B.X) | k ≤ V.data.e Y - V.pointOrbitRank x ∧ k ≤ excess hb V x}

def NonDense (f : ℕ → ℕ) (h : B.M.StableOverAlgebraics) (W : Variation B.M r) : Prop :=
  ∀ Z, PointExcess.Input False W Z → ¬ (Z : Set B.X) ⊆ closure (drops h W Z (PointExcess.threshold f B r))

theorem excess_of_defined {x : B.X} (hx : Chow.DefinedOverAlgebraics B.M.chow {x}) : excess hb V x = 0 := by
  rw [excess,(hb.envelope_eq_iff (point x)).mpr hx,V.source_defect_point,sub_self]

theorem not_dense_of_finite (f : ℕ → ℕ) (h : V.FiniteOptima) : NonDense f hb V := by
  intro Z _ hd
  refine PointExcess.not_dense_of_finite (arith:=False) h (hd.trans (closure_mono ?_))
  rintro x ⟨hx,ht,_⟩
  unfold PointExcess.threshold at ht
  exact ⟨hx,False.elim,by omega⟩

theorem generic_excess (h : V.BoundsArithmeticDrops (hb.envelope Y)) :
    ∃ D : Set B.X, IsClosed D ∧ ¬(Y : Set B.X) ⊆ D ∧ ∀ x ∈ (Y : Set B.X), x ∉ D →
      V.data.e Y - V.pointOrbitRank x ≤ excess hb V x + (sdim (hb.envelope Y) - sdim Y) := by
  obtain ⟨F,hF,hn,he⟩ := h
  obtain ⟨σ,hσ⟩ := hb.exists_outside hF hn.not_ge
  refine ⟨hb.act σ ⁻¹' F,hF.preimage (hb.act σ).continuous,fun ht => hσ (image_subset_iff.mpr ht),fun x hx ht => ?_⟩
  have hl : hb.envelope (point x) ≤ hb.envelope Y :=
    hb.envelope_le (hb.envelope_defined Y) (singleton_subset_iff.mpr (hb.le_envelope Y hx))
  have hu : V.data.e (hb.envelope Y) ≤ V.data.e (hb.envelope (point x)) := by
    by_contra! ha
    exact ht (he _ hl (hb.envelope_defined _) ha (hb.mapsTo_envelope _ σ (hb.le_envelope _ rfl)))
  have hm := V.domain_mono (hb.le_envelope Y)
  rw [Variation.source_defect_sdim] at hu
  unfold excess
  rw [Variation.source_defect_sdim]
  omega

theorem dense_of_gain {k c : ℤ} (hc : sdim (hb.envelope Y) - sdim Y ≤ c)
    (h : V.BoundsArithmeticDrops (hb.envelope Y)) (hd : PointExcess.Dense False V Y (k+c)) :
    (Y : Set B.X) ⊆ closure (drops hb V Y k) := by
  obtain ⟨D,hD,hn,he⟩ := generic_excess hb V Y h
  have hl := (sdim_strictMono B.smooth.1).monotone (hb.le_envelope Y)
  have ht : (Y : Set B.X) ⊆ D ∪ closure (drops hb V Y k) := by
    refine hd.trans (closure_minimal ?_ (hD.union isClosed_closure))
    rintro x ⟨hx,_,hk⟩
    by_cases hw : x ∈ D
    · exact Or.inl hw
    have hg := he x hx hw
    exact Or.inr (subset_closure ⟨hx,by omega,by omega⟩)
  exact (isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 _ _ hD isClosed_closure ht).resolve_left hn

end
end ZilberPink.Coordinates.OwnEnvelope
