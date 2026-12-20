import ZilberPink.MatchCompression

/-!
# Shortening an orbit comparison with an external power
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open PairGain WeightedVariation ModelObj
namespace ShortPower

variable {A B : ModelObj} {w : ℤ}

variable (V : WeightedVariation A.M w) (W : WeightedVariation B.M w) {x : A.X}

/-- A match on an arbitrary power already occurs on a power
with at most one slot for each source orbit dimension at the point. -/
theorem compress_power {D : ModelObj} {k : ℕ} {y : (D.power B k).X}
    (h : V.OrbitMatch (D.joint B W k) x y) :
    ∃ j : ℕ, (j:ℤ) ≤ V.V.pointOrbitRank x ∧ ∃ u, V.OrbitMatch (origin.joint B W j) x u := by
  let C := D.power B k
  let U := pullback (C.M.regular_const A.M x) V
  have hg : gap U (sum (D.slotList B W k)) y = 0 := sub_eq_zero.mpr h
  obtain ⟨K,hK,_,he,hn⟩ := compress U y (D.slotList B W k)
  rw [←he,hg,add_zero] at hn
  have hm (i : Fin K.length) : ∃ (f : C.X → B.X) (hf : C.M.RegularInCharts B.M f),
      pullback hf W = K.get i := by
    obtain ⟨l,_,hl⟩ := List.mem_map.mp (hK.subset (K.get_mem i))
    exact ⟨_,D.slot_regular B k l,hl⟩
  choose f hf hget using hm
  let c := Classical.arbitrary origin.X
  have hp := C.regular_powerMap origin B (C.M.regular_const origin.M c) hf
  refine ⟨K.length,hn,C.powerMap origin B (fun _ => c) f y,?_⟩
  have hq : gap U (pullback hp (origin.joint B W K.length)) y = 0 := by
    rw [C.pullback_joint_powerMap origin B W (C.M.regular_const origin.M c) hf]
    simpa only [hget,List.ofFn_get] using he.symm.trans hg
  exact sub_eq_zero.mp hq

theorem Matches.short (h : Matches V W) (z : A.X) :
    ∃ j : ℕ, (j:ℤ) ≤ V.V.pointOrbitRank z ∧ ∃ u, V.OrbitMatch (origin.joint B W j) z u := by
  obtain ⟨_,_,hm⟩ := h z
  exact compress_power V W hm

end ShortPower
end
end ZilberPink.Coordinates
