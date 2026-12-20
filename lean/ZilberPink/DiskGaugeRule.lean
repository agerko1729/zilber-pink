import ZilberPink.DiskGaugePair

/-!
# Scalar residuals of a filtered comparison and its inverse
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

open DiskFlow Metric
variable {x z : ℂ} {M N : Mat r} {S : Set ℂ}

inductive Rule (r : ℕ)
  | coeff (i j : Fin r)
  | inverse (i j : Fin r)
  | operation (u v : Vec r) (i : Fin r)

def residual (a : Fin r → ℤ) (A B : Data r) (F G : ℂ → Mat r) (z : ℂ) : Rule r → ℂ
  | .coeff i j => if a i < a j then F z i j else 0
  | .inverse i j => (G z * F z) i j - (1:Mat r) i j
  | .operation u v i => (F z).mulVec (bracket A z u v) i - bracket B z ((F z).mulVec u) ((F z).mulVec v) i

def defects (a : Fin r → ℤ) (A B : Data r) (F G : ℂ → Mat r) (q : Bool × Rule r) (z : ℂ) :=
  cond q.1 (residual a A B F G z q.2) (residual a B A G F z q.2)

theorem respects_iff : (G z * F z = 1 ∧ Respects a A B z (F z)) ↔ ∀ j, residual a A B F G z j = 0 := by
  constructor
  · rintro ⟨hi,h,hb⟩ q
    cases q with
    | coeff i j => simp only [residual,ite_eq_right_iff];exact h i j
    | inverse i j => rw [residual,hi,sub_self]
    | operation u v i => rw [residual,hb,sub_self]
  intro ht
  refine ⟨Matrix.ext fun i j => sub_eq_zero.mp (ht (.inverse i j)),fun i j hij => ?_,fun u v => ?_⟩
  · simpa only [residual,if_pos hij] using ht (.coeff i j)
  exact funext fun i => sub_eq_zero.mp (ht (.operation u v i))

theorem agreement_iff : Agreement a A B z (F z) (G z) ↔ ∀ j, defects a A B F G j z = 0 := by
  constructor
  · rintro h ⟨(_|_),q⟩
    · exact respects_iff.mp ⟨h.right,h.backward⟩ q
    exact respects_iff.mp ⟨h.left,h.forward⟩ q
  intro h
  obtain ⟨hl,hf⟩ := (@respects_iff _ a A B F G z).mpr fun q => h (true,q)
  obtain ⟨hr,hg⟩ := (@respects_iff _ a B A G F z).mpr fun q => h (false,q)
  exact ⟨hl,hr,hf,hg⟩

/-- Comparisons with arbitrary initial matrices. The differential
equations hold locally. Invertibility, filtration and bracket
compatibility are tested only on the indicated finite list. -/
def JetTest (a : Fin r → ℤ) (A B : Data r) (x : ℂ) (T : Finset ((Bool × Rule r) × ℕ)) :=
  ∃ F G, (∀ᶠ z in 𝓝 x, Between (A none) (B none) F z ∧ Between (B none) (A none) G z) ∧
    ∀ q ∈ T, iteratedDeriv q.2 (defects a A B F G q.1) x = 0

end FilteredLine
end
end ZilberPink.Fuchsian
