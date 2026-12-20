import ZilberPink.BKUVectorOrbit
import ZilberPink.DyadicIndexBound

/-!
# Finite-precision displacement by the full dyadic Hodge group

The loss for one tensor is linear in the bit length of the
marked basis height. Its multiplier depends only on the
matrix size, Hodge indices and tensor format.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

open DyadicOrbit.MatrixRows PadicLie
noncomputable section

variable {r : ℕ} {G : Set (Mat r)}

def operators (hG : RationalGroup G) : Set (Operator r) :=
  Set.range (representation (group hG 2))

private theorem lie_bound (w : ℤ) (a : Fin r → ℤ) :
    ∃ n : ℕ, ∀ {Q B} (hB : Polarized w a Q B),
      LieBound (rational_pointGroup w a B hB.basis) ((2+pointBasisHeight w a B)^n) := by
  let p := basisFormats r (MatrixWords.characterDegree w a)
  obtain ⟨C,d,hC,h⟩ := uniform_integral_lie_basis r p.1 (3*p.2)
  obtain ⟨n,hn⟩ := Legendre.CM.absorb_constant C d
  refine ⟨n,fun {Q B} hB => ?_⟩
  let b := pointBasisHeight w a B
  obtain ⟨D,hm,hk,hv⟩ := detector_of_pointBasisHeight hB
  obtain ⟨l,_,T,_,hs,ht⟩ := h (rational_pointGroup w a B hB.basis) D hm.le hk b (Nat.cast_nonneg _) hv
  refine ⟨l,T,hs,fun i j t => hn (by omega) ?_⟩
  have he : ‖(T i j t:ℂ)‖ = ((T i j t).natAbs:ℝ) := by simp
  rw [← he]
  refine (ht i j t).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact pow_le_pow_left₀ (by positivity) (by simp only [b,Nat.cast_add,Nat.cast_ofNat]; linarith) _

private theorem absorb_two {v : ℕ} (hv : 2 ≤ v) (d : ℕ) : 2 + v^d ≤ v^(d+2) := by
  have h := Legendre.CM.absorb_one hv (le_refl (v^d))
  have hh := Legendre.CM.absorb_one hv h
  simpa only [← add_assoc,one_add_one_eq_two,Nat.succ_eq_add_one] using hh

theorem point_detects (w : ℤ) (a : Fin r → ℤ) (m k : ℕ) :
    ∃ N : ℕ, ∀ {Q B} (hB : Polarized w a Q B) {b : ℕ}, pointBasisHeight w a B ≤ 2^b →
      DetectsWithLoss (pointGroup w a B) (operators (rational_pointGroup w a B hB.basis)) m k (N*(1+b)) := by
  obtain ⟨C,hC⟩ := detection_of_index r m k
  obtain ⟨n,hn⟩ := polynomial_index_and_rows r (m*k)
  obtain ⟨d,hd⟩ := lie_bound w a
  let e := (d+2)*n
  refine ⟨C+4*e,fun {Q B} hB {b} hb => ?_⟩
  let hG := rational_pointGroup w a B hB.basis
  have hc := (isConnected_pointGroup w a hB.basis).isPreconnected
  let v := 2+pointBasisHeight w a B
  have hv : 2 ≤ v := Nat.le_add_right _ _
  have hh := (hn hG hc (v^d) (hd hB)).1
  have ha : FixedAgree (pointGroup w a B) (operators hG) m k :=
    FixedAgree.of_equations (equationsAgree hG hc le_rfl (by simp) (m*k))
  apply (hC hh ha).mono
  have hl : Nat.clog 2 ((2+v^d)^n) ≤ (b+2)*e := by
    apply Nat.clog_le_of_le_pow
    have ht : v ≤ 2^(b+2) :=
      (Nat.add_le_add_left hb 2).trans (absorb_two (by decide) _)
    calc
      _ ≤ (v^(d+2))^n := Nat.pow_le_pow_left (absorb_two hv _) _
      _ = v^e := (pow_mul ..).symm
      _ ≤ (2^(b+2))^e := Nat.pow_le_pow_left ht _
      _ = _ := (pow_mul ..).symm
  calc
    _ ≤ C + 2*((b+2)*e) := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hl) _
    _ ≤ (C+4*e)*(1+b) := by nlinarith only [Nat.zero_le (C*b),Nat.zero_le (e*b)]

end
end ZilberPink.Coordinates.Tensor.BKUDetector
