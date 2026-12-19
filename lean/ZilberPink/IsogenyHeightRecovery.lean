import ZilberPink.IsogenyHeightReduced
import ZilberPink.IsogenyHeightCriterion
import ZilberPink.BoundedLieBasis

/-!
# Recovering integral match determinants from Hodge heights

In reduced markings the Weil form and length bounds control
a detecting line, hence an integral basis of the Lie algebra.
A nonzero integral intertwiner can then be chosen small.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open UpperCharts Factors HodgeSum Tensor
variable {I K : Type} {u : I → ℂ} {v : K → ℂ} {r s : ℕ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {R : Matrix (Fin s) (Fin s) ℚ}
    {H : Mat r} {B : Mat s} {P : Decomposition a H u} {D : Decomposition b B v}

private theorem absorb_real (C : ℝ) (k : ℕ) :
    ∃ N : ℕ, ∀ {d : ℕ}, 2 ≤ d → C*(d:ℝ)^k ≤ (d:ℝ)^N := by
  obtain ⟨t,ht⟩ := exists_nat_gt C
  refine ⟨t+k,fun {d} hd => ?_⟩
  rw [pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact ht.le.trans (by exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hd t))

private theorem absorb_growth {C : ℝ} (hC : 0 ≤ C) (k t : ℕ) :
    ∃ N : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {h : ℝ}, 0 ≤ h → h ≤ (d:ℝ)^t → C*(1+h)^k ≤ (d:ℝ)^N := by
  obtain ⟨N,hN⟩ := absorb_real C ((t+1)*k)
  refine ⟨N,fun {d} hd {h} hh he => le_trans ?_ (hN hd)⟩
  rw [pow_mul]
  apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) _ k) hC
  have hx : 1+(d:ℝ)^t ≤ (d:ℝ)^(t+1) := by exact_mod_cast absorb_one hd (le_rfl : d^t ≤ d^t)
  linarith only [he,hx]

theorem small_match_of_height (a : Fin r → ℤ) (t : ℕ) :
    ∃ N : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {H Q}, (hB : Polarized 1 a Q H) →
      pointBasisHeight 1 a H ≤ d^t → ∀ {I : Type} {u : I → ℂ} (P : Decomposition a H u),
        Indexed P → ∀ {i j}, Related (u i) (u j) → BoundedMatch (u i) (u j) (d^N) := by
  let p := basisFormats r (MatrixWords.characterDegree 1 a)
  obtain ⟨C,k,hC,hk⟩ := uniform_integral_lie_basis r p.1 (3*p.2)
  obtain ⟨s,hs⟩ := absorb_growth (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC.le) k t
  obtain ⟨l,hl⟩ := absorb_growth (by norm_num : (0:ℝ) ≤ 9) 1 s
  obtain ⟨N,hN⟩ := absorb_constant 2 ((l*81)*2)
  refine ⟨N,fun {d} hd {H Q} hB hb {I u} P hp {i j} hm => ?_⟩
  obtain ⟨D,hD,hD',hh⟩ := detector_of_pointBasisHeight hB
  let A := pointBasisHeight 1 a H
  obtain ⟨n,_,T,_,hT,ht⟩ := hk (rational_pointGroup 1 a H hB.basis) D hD.le hD' A (Nat.cast_nonneg _) hh
  let L := C*(1+(A:ℝ))^k
  have hL : 0 ≤ L := by positivity
  obtain ⟨m,hM,h⟩ := extract_match P hp T hT hL ht hm
  have he : 2*L ≤ (d:ℝ)^s := by
    rw [show 2*L = (2*C)*(1+(A:ℝ))^k by rw [mul_assoc]]
    exact hs hd (Nat.cast_nonneg _) (by exact_mod_cast hb)
  have he' : 9*(1+2*L) ≤ (d:ℝ)^l := by simpa only [pow_one] using hl hd (by positivity) he
  apply h.mono (hN hd (hM.trans ?_))
  rw [pow_mul,pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) he' _) _)
    (by norm_num)

theorem reduced_smallMatches (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (k t : ℕ) :
    ∃ N : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {I : Type} {u : I → ℂ} {H : Mat r}, (∀ i, u i ∉ twice) →
      Reduced a Q H u (d^k) → ∀ {h : ℕ}, LengthBound 1 a Q H h → h ≤ d^t → SmallMatches u (d^N) := by
  obtain ⟨C,l,hl⟩ := polynomial_basisHeight 1 a Q
  obtain ⟨N,hN⟩ := small_match_of_height a (C+k*l+t)
  refine ⟨N,fun {d} hd {I u H} ha hp {h} hh hq i j _ hm => ?_⟩
  obtain ⟨hB,e,he,hi,A,v,P,hA,hg,hP,hw,hv⟩ := hp
  have hf := hB.of_rational_isometry hB e hi
  have hh' := (hh.transport e he hi).of_group_eq hf hA (group_eq_grade hf.basis hA.basis hg)
  have h₁ := hl A (d^k) hA (one_le_pow₀ (by omega)) hw A hA le_rfl h hh'
  have h₂ : pointBasisHeight 1 a A ≤ d^(C+k*l+t) := by
    rw [pow_add,pow_add,pow_mul]
    exact h₁.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left hd _))) hq)
  obtain ⟨n,hn,hd',hT⟩ := hN hd hA h₂ P hP (((hv i).1.symm.trans hm).trans (hv j).1)
  have hc := (correspondence_iff_matches hn (P.pos i) (P.pos j)).mpr hT
  rw [(hv i).2,(hv j).2] at hc
  exact ⟨n,hn,hd',(correspondence_iff_periods hn (PlaneGraph.mem_pick (ha i)) (PlaneGraph.mem_pick (ha j))).mp hc⟩

end
end ZilberPink.Legendre.IsogenyHeight
