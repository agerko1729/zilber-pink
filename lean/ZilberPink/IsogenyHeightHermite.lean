import ZilberPink.IsogenyHeightEntry
import ZilberPink.IsogenyHeightIntertwine
import ZilberPink.CMHeightMarking

/-!
# Clearing elliptic correspondences by their determinant

A left integral change of marking puts a positive determinant
matrix into Hermite normal form. It then has entries bounded by
its determinant. Conjugation sends each elementary traceless
matrix to a rational matrix of polynomially bounded size.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open MatrixGroups

def BoundedMatch (x y : ℂ) (b : ℕ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ N ≤ b ∧ ∃ A : MatZ, A.det = N ∧ Matches (A.map (Int.castRingHom ℂ)) x y

variable {b c N : ℕ} {x y : ℂ}

theorem BoundedMatch.refl (x : ℂ) (hb : 1 ≤ b) : BoundedMatch x x b :=
  ⟨1,zero_lt_one,hb,1,by simp,by simp [Matches]⟩

theorem BoundedMatch.mono (h : BoundedMatch x y b) (hb : b ≤ c) : BoundedMatch x y c := by
  obtain ⟨N,hn,he,h⟩ := h
  exact ⟨N,hn,he.trans hb,h⟩

def Entries (A : MatZ) (b : ℕ) : Prop := ∀ i j, |A i j| ≤ (b:ℤ)

private theorem Entries.mul {A B : MatZ} (ha : Entries A b) (hb : Entries B c) :
    Entries (A*B) (2*b*c) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Nat.cast_mul,Nat.cast_ofNat]
  have he (k) : |A i k * B k j| ≤ (b:ℤ)*c := by
    rw [abs_mul]
    exact mul_le_mul (ha _ _) (hb _ _) (abs_nonneg _) (Nat.cast_nonneg _)
  exact (abs_add_le _ _).trans ((add_le_add (he 0) (he 1)).trans_eq (by ring))

private theorem Entries.adjugate {A : MatZ} (ha : Entries A b) : Entries A.adjugate b := by
  intro i j
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp <;> apply ha

private theorem rep_entries (hN : 0 < N) (h : N ≤ b) (R : Rep N) : Entries R.mat b := by
  have h₁ := R.top_pos
  have h₂ := R.bot_pos hN
  have hd := R.diagonal
  have hb : (N:ℤ) ≤ b := Nat.cast_le.mpr h
  have h₃ := R.reduced hN
  have h₄ := R.nonneg
  have h₅ := mul_nonneg (show 0 ≤ R.mat 0 0-1 by omega) (show 0 ≤ R.mat 1 1-1 by omega)
  have ht : R.mat 0 0 ≤ (b:ℤ) ∧ R.mat 1 1 ≤ (b:ℤ) := by constructor <;> nlinarith
  intro i j
  rw [abs_le]
  fin_cases i <;> fin_cases j <;> dsimp <;> have hl := R.low <;> omega

private theorem conjugate_entry (hN : 0 < N) (h : N ≤ b) (R : Rep N) {U : MatZ} (hu : Entries U 1)
    {T : Mat 2} (he : R.mat.map (Int.castRingHom ℂ) * U.map (Int.castRingHom ℂ) =
      T * R.mat.map (Int.castRingHom ℂ)) (i j) : Entry (T i j) (4*b^2) := by
  let f := Int.castRingHom ℂ
  let A := R.mat * U * R.mat.adjugate
  have hr := rep_entries hN h R
  have ha : Entries A (4*b^2) := by
    rw [show 4*b^2 = 2*(2*b*1)*b by ring]
    exact (hr.mul hu).mul hr.adjugate
  have hd : (R.mat * R.mat.adjugate).map f = (N:ℂ) • (1 : Mat 2) := by
    rw [Matrix.mul_adjugate,R.det]
    ext k l
    change (((N:ℤ) * (1:MatZ) k l : ℤ) : ℂ) = (N:ℂ) * (1:Mat 2) k l
    by_cases h : k = l <;> simp [Matrix.one_apply,h]
  have ht : A.map f = (N:ℂ) • T := by
    unfold A
    rw [Matrix.map_mul,Matrix.map_mul,he,mul_assoc,← Matrix.map_mul,hd,mul_smul_comm,mul_one]
  refine ⟨N,hN,by nlinarith,?_⟩
  rw [show (N:ℂ)*T i j = ↑(A i j) from (congrFun (congrFun ht i) j).symm]
  refine ⟨IntSquare.intCast _,?_⟩
  rw [Complex.norm_intCast,← Int.cast_abs]
  exact_mod_cast ha i j

variable {r : ℕ} {I : Type} {a : Fin r → ℤ} {H : Mat r} {u : I → ℂ} (P : Factors.Decomposition a H u)

theorem exists_small_marking {i j : I} (hm : BoundedMatch (u i) (u j) b) :
    ∃ g : SL(2,ℤ), ∀ T ∈ P.J, ∀ U : MatZ, Entries U 1 → (P.q i).l T = U.map (Int.castRingHom ℂ) →
      ∀ k l, Entry ((modularChange g).act ((P.q j).l T) k l) (4*b^2) := by
  obtain ⟨N,hN,hb,A,hd,he⟩ := hm
  obtain ⟨R,g,hg⟩ := Rep.exists_of_det hN A hd
  let e := modularChange g⁻¹
  refine ⟨g⁻¹,fun T ht U hu hs k l => conjugate_entry hN hb R hu ?_ k l⟩
  have hh := P.lie_matches he ht
  rw [hs,hg,Matrix.map_mul] at hh
  have hv : e.v = (g:MatZ).map (Int.castRingHom ℂ) := by
    change (↑((g⁻¹)⁻¹) : MatZ).map _ = _
    rw [inv_inv]
  rw [← hv] at hh
  have hh' := congrArg (e.l * ·) hh
  simp only [← mul_assoc,e.lv,one_mul] at hh'
  exact hh'

end
end ZilberPink.Legendre.IsogenyHeight
