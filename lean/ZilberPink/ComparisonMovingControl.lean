import ZilberPink.ComparisonMovingIndex
import ZilberPink.ComparisonMovingFrozen
import ZilberPink.ComparisonMovingRank

/-!
# Controlling the generic elliptic factors on an arithmetic subvariety
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM UpperCharts Factors
noncomputable section

variable {X I : Type} [TopologicalSpace X] [IrreducibleSpace X] [Finite I]
    {n : ℕ} {M : ProjectiveModel X n} (U : I → UpperCharts M)

theorem control_of_frozen_matches (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    ∃ N : ℕ, 0 < N ∧ ∀ {Z : Subvariety X} {x : X}, Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      ValuePattern U Z x → ∀ b, FrozenMatches U Z b →
        Control (fun i => (U i).value x x) ((max (2+M.chartCost Z) b)^N) := by
  choose a ha using fun i => discriminant_of_upperCharts (U i) hs hM
  choose c hc using fun p : I × I => polynomial_match (U p.1) (U p.2) hs hM
  obtain ⟨d,hd⟩ := Finite.exists_le a
  obtain ⟨e,he⟩ := Finite.exists_le c
  obtain ⟨k,hk⟩ := hM.exists_small_point
  let N := k*d+e+1
  have hn : 0 < N := by unfold N; omega
  refine ⟨N,hn,fun {Z x} hZ h b hb => ?_⟩
  let t := max (2+M.chartCost Z) b
  have h₂ : 2 ≤ t := (Nat.le_add_right ..).trans (le_max_left ..)
  have hle : t ≤ t^N := Nat.le_self_pow hn.ne' _
  have hp (i) := (U i).pos x x ((U i).covers x)
  refine ⟨fun i hi => ?_,fun i j hi hr => ?_⟩
  · obtain ⟨m,_,hm⟩ := exists_primitivePoints (hp i) hi
    obtain ⟨y,hy,hy₀,hy₁⟩ := hk Z hZ
    have hg := h.constant i (quadratic_j_algebraic (hp i) hi) y hy
    have hv := ha i y hy₀ hm hg.symm
    refine ⟨m,hv.trans ?_,primitivePoints_subset _ hm⟩
    apply le_trans (Nat.pow_le_pow_left (hy₁.trans (Nat.pow_le_pow_left (le_max_left (2+M.chartCost Z) b) k)) (a i))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) ((Nat.mul_le_mul_left k (hd i)).trans (by unfold N; omega))
  by_cases hj : (U i).jValue x = (U j).jValue x
  · have hg := (BoundedMatch.refl ((U i).value x x) (le_rfl : 1 ≤ 1)).transfer (hp i) (hp i) (hp i) (hp j) rfl hj
    exact hg.mono (((by omega : 1 ≤ t)).trans hle)
  by_cases ht : IsAlgebraic ℚ ((U i).jValue x) ∧ IsAlgebraic ℚ ((U j).jValue x)
  · exact (hb x h.mem i j (h.constant i ht.1) (h.constant j ht.2) ht.1 ht.2 hj hi hr).mono ((le_max_right ..).trans hle)
  obtain ⟨_,l,hl,_,hh⟩ := exists_boundedMatch (hp i) (hp j) hr
  have hg := h.paired i j l hl ((correspondence_iff_matches hl (hp i) (hp j)).mpr hh)
  have hm := hc (i,j) hZ h.mem h.generic (not_and_or.mp ht) ⟨l,hl,hg⟩
  have hv : c (i,j) ≤ N := (he _).trans (by unfold N; omega)
  exact hm.mono ((Nat.pow_le_pow_left (le_max_left ..) _).trans (Nat.pow_le_pow_right (by omega) hv))

end
end ZilberPink.Legendre.IsogenyHeight
