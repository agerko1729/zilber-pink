import ZilberPink.FrozenPowerPoints
import ZilberPink.PairGainBound
import ZilberPink.GradingOrbitPair

/-! A relative two-fiber test solely on subvarieties of the single short power. -/

namespace ZilberPink.Coordinates.ShortPower

open Set Function ModelObj WeightedVariation
noncomputable section

variable {A B : ModelObj} {w : ℤ} {d : ℕ}

variable {r : ℕ} {V : Variation A.M r} {Y : Subvariety A.X}

theorem Inputs.not_dense (h : Inputs d V) (hd : sdim Y ≤ d) : ¬ PointExcess.Dense False V Y 1 := by
  obtain ⟨D,hD,hn,he⟩ := Variation.boundsDrops_of_finite (h Y hd)
  intro hh
  refine hn.not_ge (hh.trans (closure_minimal ?_ hD))
  rintro x ⟨hx,_,ht⟩
  exact he (point x) (singleton_subset_iff.mpr hx) (by rw [V.source_defect_point];omega) rfl

theorem inputs_iff_relative_points (d : ℕ) (V : Variation A.M r) :
    Inputs d V ↔ ∀ Y, sdim Y ≤ d → V.data.p Y = sdim Y → ¬ PointExcess.Dense False V Y 1 := by
  refine ⟨fun h _ hd _ => h.not_dense hd,fun h => inputs_of_immersive_points ?_⟩
  intro C f hf hd hp
  by_contra hn
  let Y := hf.imageClosure (whole C.X)
  have he : sdim Y ≤ sdim (whole C.X) := hf.sdim_imageClosure_le _
  have hv : V.data.p Y = sdim (whole C.X) := (V.pullback_period hf A.smooth _).symm.trans hp
  have hY := V.period_le_sdim Y
  apply h Y (he.trans hd) (by omega)
  change closure (f '' univ) ⊆ closure _
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨u,_,rfl⟩
  rw [mem_closure_iff]
  intro O ho hu
  obtain ⟨x,hx,hx'⟩ := ((V.pullback hf).densePointDrop_one_iff.mpr hn) (f ⁻¹' O) (ho.preimage hf.continuous) ⟨u,hu⟩
  refine ⟨f x,hx,subset_closure (mem_image_of_mem f (mem_univ x)),False.elim,?_⟩
  rw [Variation.source_defect_sdim,(V.pullback_ranks hf A.smooth _).2,V.pullback_pointOrbitRank] at hx'
  rw [Variation.source_defect_sdim]
  change (1:ℤ) ≤ V.data.a Y - sdim (whole C.X) - V.pointOrbitRank (f x) at hx'
  omega

theorem Test.relative_pairs {U : WeightedVariation A.M w} {W : WeightedVariation B.M w}
    (h : Test d W) (hm : Matches U W) (hd : sdim Y ≤ d) : JointGrowth.PairBound U Y False 0 := by
  apply (JointGrowth.bound_iff_pair U Y False 0).mp
  apply (JointGrowth.bound_iff_one U Y False 0).mpr
  intro x _
  rw [JointGrowth.adjoin, JointGrowth.samples_singleton, zero_add]
  have hi := h.inputs_fixed (hm.frozenPair x) (empty A.M w) rfl
  rw [plus_empty] at hi
  exact hi.not_dense hd

theorem test_iff_relative_pairs (d : ℕ) (W : WeightedVariation B.M w) :
    Test d W ↔ ∀ Y : Subvariety (origin.power B (2 * (d+1))).X, sdim Y ≤ d →
      (origin.joint B W (2 * (d+1))).V.data.p Y = sdim Y →
      JointGrowth.PairBound (origin.joint B W (2 * (d+1))) Y False 0 := by
  let k := 2 * (d+1)
  let U := origin.joint B W k
  have hm : Matches U W := fun x => ⟨k,x,U.orbitMatch_self x⟩
  refine ⟨fun h _ hd _ => h.relative_pairs hm hd,fun h => (inputs_iff_relative_points d U.V).mpr ?_⟩
  intro Y hd hp
  have hb := (JointGrowth.bound_iff_pair U Y False 0).mpr (h Y hd hp)
  have hh := (JointGrowth.bound_iff U Y False 0).mp hb []
  rw [JointGrowth.adjoin,JointGrowth.samples,empty_plus,zero_add] at hh
  exact hh
end
end ZilberPink.Coordinates.ShortPower
