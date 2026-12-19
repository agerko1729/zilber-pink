import ZilberPink.AffineRationalMultiple
import ZilberPink.LegendreDeltaIntegral

/-!
# Integer translates with distinct quadratic witnesses on a rational line
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Function MvPolynomial PrimeChart Legendre
noncomputable section
namespace Amplify

variable {n : ℕ} (b : ℕ)

def shift (i : Fin n) : ℤ := b + 4*(i.val:ℤ)

def parameter (i : Fin n) : RationalPolynomial 1 := X 0 + C (shift b i : ℚ)

def cut (n : ℕ) : RationalPolynomial 1 := ∏ i : Fin n, parameter b i * (parameter b i - 1)

def val (i : Fin n) (w : Vec 1) : ℂ := w 0 + shift b i

theorem mem (w : Vec 1) : w ∈ region (rationalMap 1 (cut b n)) ↔
    ∀ i : Fin n, val b i w ≠ 0 ∧ val b i w ≠ 1 := by
  have he (i : Fin n) : MvPolynomial.eval w (rationalMap 1 (parameter b i)) = val b i w := by
    simp [parameter,rationalMap,val]
  simp only [region,cut,mem_setOf_eq,map_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies,
    map_mul,map_sub,map_one,he,mul_ne_zero_iff,sub_ne_zero]

theorem exists_offset (n : ℕ) (w : Vec 1) : ∃ b : ℕ, w ∈ region (rationalMap 1 (cut b n)) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (1 - (w 0).re)
  refine ⟨b,(mem b w).mpr fun i => ?_⟩
  have h : 1 < (val b i w).re := by
    have hi : (b:ℤ) ≤ shift b i := by unfold shift; omega
    have hr : (b:ℝ) ≤ (shift b i : ℝ) := by exact_mod_cast hi
    simp only [val,Complex.add_re,Complex.intCast_re]
    linarith
  constructor <;> intro he <;> rw [he] at h <;> norm_num at h

def witness (i : Fin n) (c : ℤ) : Vec 1 := fun _ => (c - shift b i : ℤ)

theorem val_witness (i j : Fin n) (c : ℤ) :
    val b j (witness b i c) = ((c + 4*((j.val:ℤ) - i.val) : ℤ) : ℂ) := by
  unfold val witness
  rw [← Int.cast_add]
  congr 1
  unfold shift
  ring

theorem mem_witness (i : Fin n) (c : ℤ) (hc : c = 2 ∨ c = 3) :
    witness b i c ∈ region (rationalMap 1 (cut b n)) := by
  apply (mem ..).mpr
  intro j
  rw [val_witness]
  have h₀ : c + 4*((j.val:ℤ) - i.val) ≠ 0 := by omega
  have h₁ : c + 4*((j.val:ℤ) - i.val) ≠ 1 := by omega
  exact ⟨by exact_mod_cast h₀,by exact_mod_cast h₁⟩

theorem exceptional_witness_iff (i j : Fin n) :
    val b j (witness b i 2) ∈ exceptional ↔ i = j := by
  rw [val_witness]
  let k : ℤ := 2 + 4*((j.val:ℤ) - i.val)
  constructor
  · intro h
    have he : ((k:ℚ) : ℂ) ∈ exceptional := by simpa only [Rat.cast_intCast] using h
    rcases (rational_exceptional_iff _).mp he with h | h | h
    · have : k = -1 := by exact_mod_cast h
      unfold k at this
      omega
    · have he : (k:ℚ)*2 = 1 := by rw [h]; norm_num
      have : k*2 = 1 := by exact_mod_cast he
      omega
    have : k = 2 := by exact_mod_cast h
    unfold k at this
    exact Fin.ext (by omega)
  rintro rfl
  simpa using two_exceptional

end Amplify
end
end ZilberPink.Coordinates.AffinePrincipal
