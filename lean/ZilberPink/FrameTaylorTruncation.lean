import ZilberPink.FrameTaylorPlaces

namespace ZilberPink.FrameTaylor

open Set Function Filter
open scoped Topology
noncomputable section


open OrbitDescent.Jet

variable {I J K : Type} {L : FieldOfConstants} {N : ℕ}

def MatrixClears (L : FieldOfConstants) (N k : ℕ) (A : Matrix I J ℂ) : Prop :=
  ∀ i j, Clears L N k (A i j)

theorem MatrixClears.mul [Fintype J] {k m : ℕ} {A : Matrix I J ℂ} {B : Matrix J K ℂ}
    (ha : MatrixClears L N k A) (hb : MatrixClears L N m B) : MatrixClears L N (k+m) (A*B) :=
  fun i j => Clears.sum _ fun t _ => (ha i t).mul (hb t j)

abbrev Modes (I : Type) (d : ℕ) := Fin d × I

/-- Truncated multiplication by a matrix power series. -/
def series (A : ℕ → Matrix I I ℂ) (d : ℕ) : Matrix (Modes I d) (Modes I d) ℂ :=
  fun i j => if j.1 ≤ i.1 then A (i.1.val-j.1.val) i.2 j.2 else 0

/-- Rewrite a polynomial of length d in powers of z-q, starting
in powers of z-p, retaining h terms. No division by p-q occurs. -/
def shift (I : Type) [DecidableEq I] (p q : ℂ) (d h : ℕ) : Matrix (Modes I h) (Modes I d) ℂ :=
  fun i j => if i.2 = j.2 then (j.1.val.choose i.1.val : ℂ) * (q-p)^(j.1.val-i.1.val) else 0

theorem series_clears {A : ℕ → Matrix I I ℂ} (hA : ∀ k, MatrixClears L N (k+1) (A k)) (d : ℕ) :
    MatrixClears L N d (series A d) := by
  intro i j
  unfold series
  split
  · exact (hA _ _ _).mono (by have := i.1.isLt;omega)
  · simp [Clears]

theorem shift_clears [DecidableEq I] {p q : ℂ} (hp : Clears L N 1 p) (hq : Clears L N 1 q)
    (d h : ℕ) : MatrixClears L N d (shift I p q d h) := by
  intro i j
  unfold shift
  split
  · exact ((Clears.nat _ _ _).mul ((hq.sub hp).pow _)).mono (by have := j.1.isLt;omega)
  · simp [Clears]

/-- Input series A at p and output series B at q. The intermediate
truncation retains h terms. The final coefficient indices are at p. -/
def transport [Fintype I] [DecidableEq I] (p q : ℂ) (A B : ℕ → Matrix I I ℂ) (d h : ℕ) :
    Matrix (Modes I d) (Modes I d) ℂ :=
  shift I q p h d * series B h * shift I p q d h * series A d

theorem transport_clears [Fintype I] [DecidableEq I] {p q : ℂ} {A B : ℕ → Matrix I I ℂ}
    (hp : Clears L N 1 p) (hq : Clears L N 1 q)
    (ha : ∀ k, MatrixClears L N (k+1) (A k)) (hb : ∀ k, MatrixClears L N (k+1) (B k)) (d h : ℕ) :
    MatrixClears L N (2*(d+h)) (transport p q A B d h) := by
  rw [show 2*(d+h) = h+h+d+d by omega]
  exact (((shift_clears hq hp h d).mul (series_clears hb h)).mul (shift_clears hp hq d h)).mul (series_clears ha d)

end
end ZilberPink.FrameTaylor
