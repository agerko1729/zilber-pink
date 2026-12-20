import ZilberPink.FrozenPowerPoints
import ZilberPink.GradingOrbitPair
import ZilberPink.PairGainDense

/-! A dense-set inequality for pairs is equivalent to the open point bounds after freezing one fiber. -/

namespace ZilberPink.Coordinates.ShortPower

open Set Function ModelObj WeightedVariation
noncomputable section

variable {A B : ModelObj} {w : ℤ} {d : ℕ}


open JointGrowth

def DensePairs (V : WeightedVariation A.M w) : Prop :=
  ∀ S : Set A.X, Dense S → ∃ x ∈ S, ∃ y ∈ S, V.V.data.a (whole A.X) ≤ gain V [x] y + sdim (whole A.X)

theorem densePairs_iff_frozen (V : WeightedVariation A.M w) {z : A.X} (hv : V.V.FullMonodromyLie A.smooth z) :
    DensePairs V ↔ ∀ x, (V.V.frozenPair x).OpenPointBound := by
  have he (x y : A.X) : gain V [x] y = (V.V.frozenPair x).pointOrbitRank y - V.V.pointOrbitRank x :=
    gain_pair V x y
  constructor
  · intro h x
    by_contra hn
    let S := {y | gain V [x] y + sdim (whole A.X) < V.V.data.a (whole A.X)}
    have hd : Dense S := by
      intro t
      rw [mem_closure_iff]
      intro O ho ht
      obtain ⟨y,hy,hy'⟩ := ((V.V.frozenPair x).densePointDrop_one_iff.mpr hn) O ho ⟨t,ht⟩
      refine ⟨y,hy,?_⟩
      change gain V [x] y + sdim (whole A.X) < V.V.data.a (whole A.X)
      rw [he]
      rw [Variation.source_defect_sdim,V.V.frozenPair_orbit x hv] at hy'
      omega
    obtain ⟨T,_,ht,hh⟩ := dense_pair_bound V (Y:=whole A.X) (fun t _ => hd t)
    obtain ⟨u,hu,v,hv',h₁⟩ := h T (fun t => ht (mem_univ t))
    have h₂ := hh u hu v hv'
    have h₃ := slope_le_width V S hd.nonempty [x]
    obtain ⟨y,hy,h₄⟩ := width_attained V S hd.nonempty [x]
    change gain V [x] y + sdim (whole A.X) < V.V.data.a (whole A.X) at hy
    omega
  intro h S hs
  obtain ⟨x,hx⟩ := hs.nonempty
  obtain ⟨O,ho,hn,hb⟩ := h x
  obtain ⟨y,hy,hy'⟩ := hs.exists_mem_open ho hn
  refine ⟨x,hx,y,hy,?_⟩
  have ht := hb y hy'
  rw [V.V.frozenPair_orbit x hv] at ht
  rw [he]
  omega

theorem densePairs_of_small_domain (V : WeightedVariation A.M w) (ha : V.V.data.a (whole A.X) ≤ sdim (whole A.X)) :
    DensePairs V := by
  intro S hs
  obtain ⟨x,hx⟩ := hs.nonempty
  exact ⟨x,hx,x,hx,ha.trans (le_add_of_nonneg_left (gain_nonneg V _ _))⟩

end
end ZilberPink.Coordinates.ShortPower
