import ZilberPink.DiskHeightDifference
import Mathlib.Tactic.DeriveCountable

/-!
# Countably many normalized height differences closed under maximum
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Heights
variable {R : Type}

deriving instance Countable for Form
variable [CommRing R]

instance [Countable R] : Countable (Difference R) :=
  (show Function.Injective (fun d : Difference R => (d.num,d.den)) by
    rintro ⟨a,b,h⟩ ⟨c,d,h'⟩ he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl).countable

structure Probe (R : Type) [CommRing R] where
  D : Difference R
  n : ℕ
  pos : 0 < n

namespace Probe

instance [Countable R] : Countable (Probe R) :=
  (show Function.Injective (fun p : Probe R => (p.D,p.n)) by
    rintro ⟨a,b,h⟩ ⟨c,d,h'⟩ he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl).countable

def factor (p : Probe R) := (p.n:ℝ) * Real.log 2
theorem factor_pos (p : Probe R) : 0 < p.factor := mul_pos (Nat.cast_pos.mpr p.pos) (Real.log_pos (by norm_num))

def value (p : Probe R) (φ : R → ℝ) := p.D.value φ / p.factor

def zero : Probe R := ⟨.zero,1,Nat.zero_lt_one⟩

theorem zero_value (φ : R → ℝ) : zero.value φ = 0 := by simp [value,zero,Difference.zero_value]

def join (p q : Probe R) : Probe R :=
  ⟨(p.D.scale q.n).join (q.D.scale p.n),p.n*q.n,Nat.mul_pos p.pos q.pos⟩

theorem join_value (p q : Probe R) (φ : R → ℝ) :
    (p.join q).value φ = max (p.value φ) (q.value φ) := by
  unfold value
  rw [show (p.join q).D = (p.D.scale q.n).join (q.D.scale p.n) from rfl,Difference.join_value,
    Difference.scale_value,Difference.scale_value,← max_div_div_right (p.join q).factor_pos.le]
  have hp : (p.n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.pos.ne'
  have hq : (q.n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [factor,join,Nat.cast_mul]
  congr 1 <;> field_simp

def cap (t : Form R) (a b : ℕ) (h : 0 < b) : Probe R := ⟨(Difference.cap t).scale a,b,h⟩

theorem cap_value (t : Form R) (a b : ℕ) (h : 0 < b) (φ : R → ℝ) (hφ : φ 2 = 2) :
    (cap t a b h).value φ = ((a:ℝ)/b) * (max (Real.log 2 - t.value φ) 0 / Real.log 2) := by
  simp only [value,factor,cap,Difference.scale_value,Difference.cap_value,hφ,max_eq_right (by norm_num : (1:ℝ)≤2)]
  ring

end Probe

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments
