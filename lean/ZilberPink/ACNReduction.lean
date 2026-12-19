import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NoncommRing

/-!
# Congruence to the identity matrix at an integral level

The geometric sum of the powers is nonsingular at
depths prime to the residue characteristic.
-/

namespace ZilberPink.PrincipalLevel

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev cast (K : Type) [CommRing K] : Matrix ι ι ℤ →+* Matrix ι ι K :=
  (Int.castRingHom K).mapMatrix

def AtLevel (m : ℕ) (A : Matrix ι ι ℤ) : Prop := cast (ZMod m) A = 1

variable {m p n : ℕ} {A : Matrix ι ι ℤ}

theorem AtLevel.pow (h : AtLevel m A) (n : ℕ) : AtLevel m (A^n) := by
  rw [AtLevel,map_pow,h,one_pow]

theorem AtLevel.expand (h : AtLevel m A) : ∃ B, A = 1 + (m:ℤ) • B := by
  have he : cast (ZMod m) (A-1) = 0 := by rw [map_sub,h,map_one,sub_self]
  have hd (i j : ι) : (m:ℤ) ∣ (A-1) i j :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (congrFun he i) j)
  choose B hB using hd
  exact ⟨B,sub_eq_iff_eq_add'.mp (funext fun i => funext fun j => hB i j)⟩

theorem level_add (m : ℕ) (B : Matrix ι ι ℤ) : AtLevel m (1 + (m:ℤ) • B) := by
  have h : cast (ZMod m) ((m:ℤ) • B) = 0 := by
    ext i j
    change (((m:ℤ) * B i j : ℤ) : ZMod m) = 0
    rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
  rw [AtLevel,map_add,map_one,h,add_zero]

theorem AtLevel.of_dvd (h : AtLevel m A) (hd : p ∣ m) : AtLevel p A := by
  obtain ⟨B,rfl⟩ := h.expand
  obtain ⟨a,rfl⟩ := hd
  rw [Nat.cast_mul,mul_smul]
  exact level_add _ _

theorem det_ne_of_mod {k : ℕ} (h : (cast (ZMod k) A).det ≠ 0) : A.det ≠ 0 := by
  intro he
  exact h (by rw [cast,← RingHom.map_det,he,map_zero])

theorem AtLevel.det_ne [Nontrivial (ZMod m)] (h : AtLevel m A) : A.det ≠ 0 :=
  det_ne_of_mod (k := m) (by rw [h,Matrix.det_one]; exact one_ne_zero)

def geom (A : Matrix ι ι ℤ) (n : ℕ) := ∑ j ∈ Finset.range n, A^j

theorem AtLevel.geom_ne [Fact p.Prime] (h : AtLevel p A) (hn : ¬ p ∣ n) : (geom A n).det ≠ 0 := by
  apply det_ne_of_mod (k := p)
  have he : cast (ZMod p) (geom A n) = (n : ZMod p) • 1 := by
    unfold AtLevel at h
    simp only [geom,map_sum,map_pow,h,one_pow,Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul]
  rw [he,Matrix.det_smul,Matrix.det_one,mul_one]
  exact pow_ne_zero _ ((ZMod.natCast_eq_zero_iff _ _).not.mpr hn)

end

end ZilberPink.PrincipalLevel
