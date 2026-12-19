import ZilberPink.EnergyPathPolynomial
import ZilberPink.YWFamily

/-!
# A polynomial upper bound for the required precision
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Motion

/-- A common majorant for the rank, degrees, the marked parameter,
and the initial energy and its reciprocal. The fiber condition is separate. -/
structure Bounds (r q n d : ℕ) (t E K : ℝ) : Prop where
  rank : 1 + (r:ℝ) ≤ K
  sites : 1 + (q:ℝ) ≤ K
  removed : 1 + (n:ℝ) ≤ K
  degree : (d:ℝ) ≤ K
  height : 1 + t ≤ K
  initial : 1 + 4*E ≤ K
  inverse : E⁻¹ ≤ K

private theorem trace_bound {r q : ℕ} {H M L K : ℝ} (hk : 1 ≤ K) (hm : 1 ≤ M)
    (hr : (r:ℝ) ≤ K) (hq : 1 + (q:ℝ) ≤ K) (hL : 0 ≤ L) (hl : L ≤ K*M) (hh : H ≤ M) :
    shortBound r q L (16*H) ≤ 20000000000 * K^4 * M^2 := by
  have hq' : (q:ℝ) ≤ K := by linarith only [hq]
  have hkm : K ≤ K*M := le_mul_of_one_le_right (by positivity) hm
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (q:ℝ)+1 by positivity)
  have hv : 1+L+Real.log (q+1) ≤ 2*K*M := by linarith only [hlog,hq,hl,hkm]
  have hw := Real.log_nonneg (show 1 ≤ (q:ℝ)+1 by exact le_add_of_nonneg_left (by positivity))
  have hc : coefficient q L ≤ 2000000000*K^2*M := by
    unfold coefficient
    calc
      _ ≤ 1536 * (600000 * K * (2*K*M)) := by gcongr
      _ ≤ _ := by nlinarith only [show 0 ≤ K^2*M by positivity]
  have hs : Real.sqrt (16*H) ≤ 4*M :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hh,hm]⟩
  have h₀ := coefficient_nonneg q hL
  have ha := Real.log_le_sub_one_of_pos (show 0 < 1+(r:ℝ) by positivity)
  have hb : K ≤ K^4*M^2 := by
    calc
      _ ≤ K * (K^3 * M^2) := le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk) (one_le_pow₀ hm))
      _ = _ := by ring
  unfold shortBound
  calc
    _ ≤ K + 2*K^2*(2000000000*K^2*M)*(4*M) := by gcongr; linarith only [ha,hr]
    _ ≤ _ := by linarith only [hb,hk]

theorem polynomial_precision :
    ∃ C : ℝ, 0 < C ∧ ∀ (r q n d : ℕ) (t E K L m : ℝ),
      let T := wordDepth (gradientCost q) n d t E
      0 ≤ t → 0 < E → Bounds r q n d t E K → 0 ≤ L → L ≤ K*(1+2*T) →
      C*K^58 < m → shortBound r q L (16*(2*T)) < (m-1)*Real.log 2 := by
  obtain ⟨A,hA,hA'⟩ := wordDepth_polynomial
  let B := 20000000000*(1+2*A)^2
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨1+B/Real.log 2,by unfold B; positivity,?_⟩
  intro r q n d t E K L m T ht he hb hL hL' hm
  obtain ⟨hr,hq,hn,hd,hh,h₀,hi⟩ := hb
  have hk : 1 ≤ K := by linarith only [hh,ht]
  have hT : T ≤ A*K^27 := by
    refine (hA' q n d t E ht he).trans ?_
    rw [div_eq_mul_inv]
    calc
      _ ≤ A*K^12*K^6*K^3*K^2*K^3*K := by gcongr
      _ = _ := by ring
  have hp : 1 ≤ K^27 := one_le_pow₀ hk
  let M := (1+2*A)*K^27
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith only [hA]) hp
  have hT' : 1+2*T ≤ M := by unfold M; linarith only [hp,hT]
  have hr' : (r:ℝ) ≤ K := by linarith only [hr]
  have hb' := trace_bound hk hM hr' hq hL (hL'.trans (mul_le_mul_of_nonneg_left hT' (by positivity)))
    (show 2*T ≤ M by linarith only [hT'])
  rw [show 20000000000*K^4*M^2 = B*K^58 by unfold M B; ring] at hb'
  have hlt : B*K^58/Real.log 2 < m-1 := by
    rw [add_mul,one_mul,div_mul_eq_mul_div] at hm
    linarith only [hm,show 1 ≤ K^58 from one_le_pow₀ hk]
  exact hb'.trans_lt ((div_lt_iff₀ hl).mp hlt)

end
end ZilberPink.Energy.Characters
