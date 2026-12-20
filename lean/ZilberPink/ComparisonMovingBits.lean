import ZilberPink.ComparisonMovingFrozen
import ZilberPink.IsogenyHeightBits

/-!
# Controlling frozen matches by determinant bit lengths

For each arithmetic subvariety choose one point of polynomial
arithmetic cost. Only algebraic values of the two fixed scalar
graphs at that point require bounds.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates UpperCharts Factors CM Filter Precision
noncomputable section

theorem DeterminantBits.match_of_invariants (h : DeterminantBits) (d : ℕ) :
    ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ b : ℕ in atTop, ∀ {z w : ℂ},
      0 < z.im → 0 < w.im → ¬QuadraticSlope z → Cost (Delta.J z + 768) (b^d) →
      Cost (Delta.J w + 768) (b^d) → Related z w → BoundedMatch z w (2^H b) := by
  obtain ⟨a,ha⟩ := uniform_parameter_cost
  obtain ⟨D,hD,hd⟩ := h
  let k := (d+1)*(a+1)
  have hk : 0 < k := by unfold k; positivity
  let v := fun b : ℕ => b^k
  have hv : Tendsto v atTop atTop := tendsto_atTop.mpr fun c =>
    (eventually_ge_atTop c).mono fun b hb => hb.trans (Nat.le_self_pow hk.ne' _)
  have he : Subpower atTop (D ∘ v) v := fun t => hv.eventually (hD t)
  refine ⟨D ∘ v,he.of_power_scale hk (.of_forall fun _ => le_rfl),?_⟩
  filter_upwards [eventually_ge_atTop 2,hv.eventually hd] with b hb hd z w hz hw hq h₁ h₂ hr
  obtain ⟨u,hu,hu',hu''⟩ := exists_jInvariant (Delta.J z + 768)
  obtain ⟨t,ht,ht',ht''⟩ := exists_jInvariant (Delta.J w + 768)
  have hu₀ : u ∉ twice := by simp [twice,hu,hu']
  have ht₀ : t ∉ twice := by simp [twice,ht,ht']
  obtain ⟨_,m,hm,_,he⟩ := exists_boundedMatch hz hw hr
  have he' := (correspondence_iff_matches hm hz hw).mpr he
  rw [← hu'',← ht''] at he'
  have hp := (periodMatch_iff_correspondence hu₀ ht₀).mpr ⟨m,hm,he'⟩
  have hc (x) (hx : x ∉ twice) (hh : Cost (jInvariant x) (b^d)) : Cost x (v b) := by
    have hd' : 2 ≤ b^(d+1) := hb.trans (Nat.le_self_pow (by omega) _)
    have hb' := ha hd' hx (hh.mono (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)))
    unfold v k
    rw [pow_mul]
    exact hb'.mono (Nat.pow_le_pow_right (by omega) (Nat.le_succ a))
  have h₃ := PlaneGraph.mem_pick hu₀
  have h₄ := PlaneGraph.mem_pick ht₀
  have hn : u ∉ exceptional := fun h =>
    hq (Delta.quadratic_of_J_eq hz ((Patch.pick _).positive_value h₃) h.2.2
      (add_right_cancel ((Delta.J_patch _ h₃).trans hu'').symm))
  have hh := hd hu₀ ht₀ (hc _ hu₀ (hu''.symm ▸ h₁)) (hc _ ht₀ (ht''.symm ▸ h₂)) hn hp
  exact hh.transfer ((Patch.pick _).positive_value h₃) ((Patch.pick _).positive_value h₄) hz hw
    ((Delta.J_patch _ h₃).trans hu'') ((Delta.J_patch _ h₄).trans ht'')

variable {X I : Type} [TopologicalSpace X] [IrreducibleSpace X] [Finite I] {n : ℕ}
    {M : ProjectiveModel X n} (U : I → UpperCharts M)

theorem DeterminantBits.frozen (h : DeterminantBits) (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ b : ℕ in atTop, ∀ Z : Subvariety X,
      Chow.DefinedOverAlgebraics M.chow (Z : Set X) → M.chartCost Z ≤ b → FrozenMatches U Z (2^H b) := by
  obtain ⟨k,hk⟩ := hM.exists_small_point
  choose t ht using fun i => hM.algebraic_value_budget ((U i).isClosed_jValue_graph hs)
  obtain ⟨a,ha⟩ := Finite.exists_le t
  obtain ⟨H,hH,hb⟩ := h.match_of_invariants (2*k*a)
  refine ⟨H,hH,?_⟩
  filter_upwards [eventually_ge_atTop 2,hb] with b hb hh Z hZ hle
  obtain ⟨x,hx,h₀,h₁⟩ := hk Z hZ
  have hc (i) (hi : IsAlgebraic ℚ ((U i).jValue x)) : Cost ((U i).jValue x) (b^(2*k*a)) := by
    apply Cost.mono (ht i x h₀ hi)
    have h₂ : 2+M.chartCost Z ≤ b^2 := by nlinarith only [hb,hle]
    apply le_trans (Nat.pow_le_pow_left (h₁.trans (Nat.pow_le_pow_left h₂ _)) _)
    rw [← pow_mul,← pow_mul,← mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (ha i))
  refine AlgebraicMatches.frozen ?_ hx
  intro i j hi hj _ hn hr
  exact hh ((U i).pos _ _ ((U i).covers _)) ((U j).pos _ _ ((U j).covers _)) hn (hc i hi) (hc j hj) hr

end
end ZilberPink.Legendre.IsogenyHeight
