import ZilberPink.ComparisonCostScalar
import ZilberPink.IsogenyHeightIndex

/-!
# Cost of Legendre parameters recovered from an algebraic invariant
-/

namespace ZilberPink.Legendre.IsogenyHeight

open MvPolynomial Coordinates Precision UpperCharts
noncomputable section

private def parameterTest : MvPolynomial (Fin 2) ℚ :=
  256*(1-X 0 + (X 0)^2)^3 - X 1 * (X 0)^2 * (1-X 0)^2

theorem uniform_parameter_cost :
    ∃ N : ℕ, ∀ {b : ℕ}, 2 ≤ b → ∀ {x : ℂ}, x ∉ twice → Cost (jInvariant x) b → Cost x (b^N) := by
  classical
  let p := parameterTest.map (algebraMap ℚ ℂ)
  have he (z w : ℂ) : (specializeHead p (fun _ : Fin 1 => w)).eval z =
      256*(1-z+z^2)^3 - w*z^2*(1-z)^2 := by
    rw [specializeHead,← eval_eq_eval_mv_eval']
    simp only [p,parameterTest,map_sub,map_mul,map_add,map_pow,map_ofNat,map_one,map_X,eval_X]
    rfl
  have hp : ∀ q ∈ ({p} : Finset (MvPolynomial (Fin 2) ℂ)), ∀ j, IsAlgebraic ℚ (q.coeff j) := by
    intro q hq j
    rw [Finset.mem_singleton.mp hq]
    unfold p
    rw [coeff_map]
    exact isAlgebraic_algebraMap _
  obtain ⟨C,hC⟩ := finite_root_cost (n:=1) {p} hp
  refine ⟨C+2,fun {b} hb {x} hx hc => ?_⟩
  have h : x ≠ 0 ∧ x ≠ 1 := by simpa [twice] using hx
  let t := fun _ : Fin 1 => jInvariant x
  have hn : specializeHead p t ≠ 0 := by
    intro hh
    have ht := he 0 (jInvariant x)
    rw [hh,Polynomial.eval_zero] at ht
    norm_num at ht
  have hz : (specializeHead p t).eval x = 0 := by
    rw [he,jInvariant,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ h.1)
      (pow_ne_zero _ (sub_ne_zero.mpr h.2.symm))),sub_self]
  have hm : C*(1+b) ≤ b^(C+2) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb C)) (by nlinarith)
  exact (hC _ _ _ (Finset.mem_singleton_self p) hn hz hc).mono ((Nat.mul_le_mul_left _ (by omega)).trans hm) hm

theorem DeterminantBound.match_of_invariants (h : DeterminantBound) :
    ∃ N : ℕ, ∀ {b : ℕ}, 2 ≤ b → ∀ {z w : ℂ}, 0 < z.im → 0 < w.im → ¬QuadraticSlope z →
      Cost (Delta.J z + 768) b → Cost (Delta.J w + 768) b → Factors.Related z w → BoundedMatch z w (b^N) := by
  obtain ⟨a,ha⟩ := uniform_parameter_cost
  obtain ⟨c,hc⟩ := determinantBound_iff_matchIndex.mp h
  refine ⟨(a+1)*c,fun {b} hb {z w} hz hw hq h₁ h₂ hr => ?_⟩
  obtain ⟨u,hu,hu',hu''⟩ := exists_jInvariant (Delta.J z + 768)
  obtain ⟨v,hv,hv',hv''⟩ := exists_jInvariant (Delta.J w + 768)
  have hu₀ : u ∉ twice := by simp [twice,hu,hu']
  have hv₀ : v ∉ twice := by simp [twice,hv,hv']
  obtain ⟨_,k,hk,_,ht⟩ := exists_boundedMatch hz hw hr
  have ht' := (CM.correspondence_iff_matches hk hz hw).mpr ht
  rw [← hu'',← hv''] at ht'
  have hp := (periodMatch_iff_correspondence hu₀ hv₀).mpr ⟨k,hk,ht'⟩
  obtain ⟨hm,hh⟩ := matchIndex_spec hu₀ hv₀ hp
  rw [hu'',hv''] at hh
  refine ⟨_,hm,?_,(CM.correspondence_iff_matches hm hz hw).mp hh⟩
  rw [pow_mul]
  have hle : b^a ≤ b^(a+1) := Nat.pow_le_pow_right (by omega) (by omega)
  refine hc (hb.trans (Nat.le_self_pow (by omega) _)) hu₀ hv₀ ((ha hb hu₀ (hu''.symm ▸ h₁)).mono hle)
    ((ha hb hv₀ (hv''.symm ▸ h₂)).mono hle) ?_
  intro he
  have he' := PlaneGraph.mem_pick hu₀
  exact hq (Delta.quadratic_of_J_eq hz ((Patch.pick _).positive_value he') he.2.2
    (add_right_cancel ((Delta.J_patch _ he').trans hu'').symm))

end
end ZilberPink.Legendre.IsogenyHeight
