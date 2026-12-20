import ZilberPink.HeckeDriveTriangular
import ZilberPink.HeckeDegreeSheet

/-!
# Prescribed determinants on diagonal Hecke sheets

The integer shifts on both sides of a diagonal matrix
are modular transformations. A pivot of lower left
entry one stays on the sheet with the original degree.
-/

namespace ZilberPink.Legendre.HeckeDrive

open Set CM CM.HeckeDegree MatrixGroups
noncomputable section

def run (P : Param) (z : ℂ) := (P.2.1:ℂ) + (P.1:ℂ) * z / (1 + (P.2.2:ℂ) * z)

def value (z : ℂ) := Delta.J z + 768

def OnSheet (n : ℕ) (P : Param) : Prop :=
  0 < P.1 ∧ ∀ z : ℂ, 0 < z.im → ∃ t : ℂ, 0 < t.im ∧ sheet n t = ![value z,value (run P z)]

theorem den_ne (P : Param) {z : ℂ} (hz : 0 < z.im) : 1 + (P.2.2:ℂ)*z ≠ 0 := by
  intro he
  have him : P.2.2 * z.im = 0 := by simpa [Complex.mul_im] using congrArg Complex.im he
  simp [(mul_eq_zero.mp him).resolve_right hz.ne'] at he

theorem im_run (P : Param) (z : ℂ) : (run P z).im = P.1 * z.im / Complex.normSq (1 + (P.2.2:ℂ)*z) := by
  simp [run,Complex.div_im,Complex.mul_re,Complex.mul_im]
  ring

theorem positive {P : Param} (hP : 0 < P.1) {z : ℂ} (hz : 0 < z.im) : 0 < (run P z).im := by
  rw [im_run]
  exact div_pos (mul_pos hP hz) (Complex.normSq_pos.mpr (den_ne P hz))

theorem onSheet_pivot {n : ℕ} (hn : 0 < n) (a b : ℤ) (hb : b ≠ 0) : OnSheet n (pivot n a b) := by
  refine ⟨div_pos (by exact_mod_cast hn) (sq_pos_of_ne_zero (by exact_mod_cast hb)),fun z hz => ?_⟩
  let H : SL(2,ℤ) := ⟨!![1,b;0,1],by simp [Matrix.det_fin_two]⟩
  let G : SL(2,ℤ) := ⟨!![a,-1;1,0],by simp [Matrix.det_fin_two]⟩
  let t := (z + b) / n
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ht : (n:ℂ)*t = z + b := mul_div_cancel₀ _ hn'
  have ht' : 0 < t.im := by
    have hm := congrArg Complex.im ht
    simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero,Complex.add_im,Complex.intCast_im] at hm
    exact pos_of_mul_pos_right (hm.symm ▸ hz) (Nat.cast_nonneg _)
  have he : frac H z = (n:ℂ)*t := by rw [ht];simp [H,frac,row]
  have he' : frac G t = run (pivot n a b) z := by
    have hb' : (b:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hz' : z + (b:ℂ) ≠ 0 := fun e => hz.ne' (by simpa using congrArg Complex.im e)
    have hz'' : (b:ℂ) + z ≠ 0 := by rwa [add_comm]
    simp [G,row,frac,run,pivot,t]
    field_simp
    ring
  refine ⟨t,ht',?_⟩
  rw [sheet,← he,← he']
  simp only [value,Delta.modular_J.frac H hz,Delta.modular_J.frac G ht']

def Rational (P : Param) : Prop := ∃ a b c : ℚ, P = ((a:ℝ),(b:ℝ),(c:ℝ))

private theorem rational_pivot (n : ℕ) (a b : ℤ) : Rational (pivot n a b) :=
  ⟨n/(b:ℚ)^2,a-(n:ℚ)/b,(b:ℚ)⁻¹,by simp [pivot]⟩

def sheets (N : Set ℕ) : Set Param := {P | Rational P ∧ ∃ n ∈ N, 0 < n ∧ OnSheet n P}

theorem triangular {N : Set ℕ} (hN : N.Infinite) {u : ℝ} (hu : 0 < u) (v : ℝ) : (u,v,0) ∈ closure (sheets N) :=
  triangular_mem hN (closure (sheets N)) isClosed_closure
    (fun n h hn a b hb => subset_closure ⟨rational_pivot n a b,n,h,hn,onSheet_pivot hn a b hb⟩) hu v

end
end ZilberPink.Legendre.HeckeDrive
