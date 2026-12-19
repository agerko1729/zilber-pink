import ZilberPink.DiskHeightForms

/-!
# Local differences of tuple heights

The differences used for complex tests vanish when the local size of
two is at most one. Positive integral combinations and maxima preserve
that property.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Heights
variable {R : Type}

variable [CommRing R]

structure Difference (R : Type) [CommRing R] where
  num : Form R
  den : Form R
  cancels : ∀ φ : R → ℝ, φ 2 ≤ 1 → num.value φ = den.value φ

namespace Difference

def value (φ : R → ℝ) (p : Difference R) := p.num.value φ - p.den.value φ

def zero : Difference R := ⟨.atom 1,.atom 1,fun _ _ => rfl⟩

theorem zero_value (φ : R → ℝ) : zero.value φ = 0 := sub_self _

def add (p q : Difference R) : Difference R :=
  ⟨.tensor p.num q.num,.tensor p.den q.den,fun f h => by simp only [Form.value,p.cancels f h,q.cancels f h]⟩

theorem add_value (p q : Difference R) (φ : R → ℝ) :
    (p.add q).value φ = p.value φ + q.value φ := by unfold value add; simp only [Form.value]; ring

def scale : ℕ → Difference R → Difference R
  | 0,_ => zero
  | n+1,p => (scale n p).add p

theorem scale_value (p : Difference R) (φ : R → ℝ) (n : ℕ) :
    (p.scale n).value φ = n * p.value φ := by
  induction n with
  | zero => simp [scale,zero_value]
  | succ n h => rw [scale,add_value,h,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

def join (p q : Difference R) : Difference R :=
  ⟨.join (.tensor p.num q.den) (.tensor p.den q.num),.tensor p.den q.den,
    fun f h => by simp only [Form.value,p.cancels f h,q.cancels f h,max_self]⟩

theorem join_value (p q : Difference R) (φ : R → ℝ) :
    (p.join q).value φ = max (p.value φ) (q.value φ) := by
  unfold value join
  simp only [Form.value]
  rw [← max_sub_sub_right]
  congr 1 <;> ring

/-- A local test bounded by the logarithmic size of two. -/
def cap (t : Form R) : Difference R :=
  ⟨.join (.atom 2) t,t,fun f h => by rw [Form.value,Form.value,max_eq_left h,Real.log_one,max_eq_right (t.nonneg f)]⟩

theorem cap_value (t : Form R) (φ : R → ℝ) :
    (cap t).value φ = max (Real.log (max 1 (φ 2)) - t.value φ) 0 := by
  unfold cap value
  simp only [Form.value]
  rw [← max_sub_sub_right,sub_self]

end Difference

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments
