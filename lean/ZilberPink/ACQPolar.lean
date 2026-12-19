import ZilberPink.ACQBoxes
import ZilberPink.ACQInvariant

/-!
# Polarization after tensoring with the elliptic half-plane
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix HodgeSum

noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r} {z : ℂ}

def elliptic (z : ℂ) (B : Mat r) : Mat (r+r) := double z 1 (star z) B

def unionVec (z : ℂ) (x y : Vec r) := mix z 1 (star z) x y

theorem im_ne (hz : 0 < z.im) : star z - z ≠ 0 := by
  intro h
  have he := congrArg Complex.im (sub_eq_zero.mp h)
  simp only [Complex.star_def,Complex.conj_im] at he
  linarith

theorem union_star (z : ℂ) (x y : Vec r) :
    star (unionVec z x y) = unionVec z (star y) (star x) := by
  ext i
  induction i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat,unionVec,mix,add_comm]

theorem union_pair (z : ℂ) (Q : Matrix (Fin r) (Fin r) ℚ) (x y u v : Vec r) :
    pairing (polar Q) (unionVec z x y) (unionVec z u v) =
      (star z - z) * (pairing Q x v - pairing Q y u) := by
  rw [polar_pair]
  simp only [unionVec,mix,one_smul,left_append,right_append,pairing_eq_dotProduct,mulVec_add,mulVec_smul,
    add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem union_energy (z : ℂ) (Q : Matrix (Fin r) (Fin r) ℚ) (p w : ℤ) (x y : Vec r) :
    (Complex.I ^ (2*p-(w+1)) * pairing (polar Q) (unionVec z x y) (star (unionVec z x y))).re =
      2 * z.im * ((Complex.I ^ (2*(p-1)-w) * pairing Q x (star x)).re +
        (Complex.I ^ (2*p-w) * pairing Q y (star y)).re) := by
  rw [union_star,union_pair]
  have hz : star z - z = -(↑(2*z.im):ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_im,Complex.mul_re]
    ring
  have h₁ : Complex.I ^ (2*p-(w+1)) * Complex.I = Complex.I ^ (2*p-w) := by
    rw [← zpow_add_one₀ Complex.I_ne_zero]; congr 1; omega
  have h₂ : Complex.I ^ (2*(p-1)-w) = -Complex.I ^ (2*p-w) := by
    simpa [HodgeMinors.twist] using HodgeMinors.twist_pred w 1 p
  have he (s t : ℂ) : Complex.I ^ (2*p-(w+1)) * ((star z-z) * (s - t)) =
      (↑(2*z.im):ℂ) * (Complex.I ^ (2*(p-1)-w)*s + Complex.I ^ (2*p-w)*t) := by
    rw [hz,h₂,← h₁]
    ring
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re]

theorem elliptic_piece (a : Fin r → ℤ) (z : ℂ) (B : Mat r) (p : ℤ) (v : Vec (r+r)) :
    v ∈ piece (label a) (elliptic z B) p ↔
      ∃ x ∈ piece a B (p-1), ∃ y ∈ piece a B p, unionVec z x y = v :=
  piece_double ..

theorem elliptic_polarized (hB : Polarized w a Q B) (hz : 0 < z.im) :
    Polarized (w+1) (label a) (polar Q) (elliptic z B) where
  basis := double_det hB.basis (by simpa using im_ne hz)
  nondegenerate := polar_det hB.nondegenerate
  parity i j := by
    rw [zpow_add_one₀ (by norm_num : (-1:ℚ) ≠ 0)]
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [-Fin.natAdd_eq_addNat,polar,← hB.parity]
  realForm p v hv := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (elliptic_piece ..).mp hv
    rw [union_star,elliptic_piece]
    refine ⟨star y,?_,star x,?_,rfl⟩
    · rw [show w+1-p-1=w-p by omega]; exact hB.realForm _ _ hy
    rw [show w+1-p=w-(p-1) by omega]; exact hB.realForm _ _ hx
  orthogonal p q v u hv hu hn := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (elliptic_piece ..).mp hv
    obtain ⟨s,hs,t,ht,rfl⟩ := (elliptic_piece ..).mp hu
    rw [union_pair,hB.orthogonal _ _ _ _ hx ht (by omega),hB.orthogonal _ _ _ _ hy hs (by omega),
      sub_self,mul_zero]
  positive p v hv hn := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (elliptic_piece ..).mp hv
    rw [union_energy]
    apply mul_pos (by positivity)
    by_cases h₁ : x = 0
    · have h₂ : y ≠ 0 := by
        intro he
        apply hn
        ext i
        induction i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat,unionVec,mix,he,h₁]
      simpa [h₁,pairing] using hB.positive _ _ hy h₂
    by_cases h₂ : y = 0
    · simpa [h₂,pairing] using hB.positive _ _ hx h₁
    exact add_pos (hB.positive _ _ hx h₁) (hB.positive _ _ hy h₂)

end
end ZilberPink.Coordinates.WeightEstimate
