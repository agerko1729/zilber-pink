import ZilberPink.SpinBiMap
import ZilberPink.SpinCrossNeutral
import ZilberPink.PermutedSpinAlgebra

/-!
# Restricting and extending infinitesimal comparisons
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open Matrix Infinitesimal
open scoped Matrix.Norms.Frobenius
variable {δ : ArithmeticDerivation} {x : ℂ} {F : ℂ → Mat r} {N : Mat r} {n : ℕ}

open AffineLine PlaneVariation
variable {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}
    {a b : Fin 3 → ℤ} {H H' : ℂ → Mat 3} {v w : ℂ → Vec 3} {s t : ℂ} {R : RationalChange 3}
    {L T : Block r}

theorem restrict_sub (L T : Block r) (A B : Mat r) :
    restrict L T (A-B) = restrict L T A - restrict L T B := by
  simp only [restrict,Matrix.mul_sub,Matrix.sub_mul]

theorem restrict_action (L T : Block r) (D : ℂ → Mat r) (A : Mat 3) (s t : ℂ) :
    restrict L T (deltaAction D (insert L T A) s t) = Cross.deltaAction (L.proj.l ∘ D) (T.proj.l ∘ D) A s t := by
  unfold deltaAction Cross.deltaAction insert
  rw [restrict_sub]
  simp only [restrict,Function.comp_apply,MTQuotient.l_apply,Matrix.mul_assoc,L.proj.right_inv,Matrix.mul_one]
  rw [←Matrix.mul_assoc T.proj.q T.proj.sectionMap,T.proj.right_inv,Matrix.one_mul]

theorem quotient_action {ι : Type} [Fintype ι] (K : Blocks W ι) (h : ∀ j, (K.part j).Traceless N) (j : ι) :
    (K.part j).proj.q * N = (K.part j).proj.l N * (K.part j).proj.q := by
  classical
  let Q := (K.part j).proj
  have he (k) : Q.q * N * (K.part k).proj.sectionMap = Q.l N * Q.q * (K.part k).proj.sectionMap := by
    by_cases hh : j = k
    · subst k
      change Q.q * N * Q.sectionMap = Q.l N * Q.q * Q.sectionMap
      rw [Matrix.mul_assoc (Q.l N),Q.right_inv,Matrix.mul_one,MTQuotient.l_apply]
    have hd : Q.q * (K.part k).proj.sectionMap = 0 := K.disjoint j k hh
    rw [Matrix.mul_assoc Q.q,(h k).lift,←Matrix.mul_assoc,hd,Matrix.zero_mul,Matrix.mul_assoc,hd,Matrix.mul_zero]
  suffices hh : (Q.q * N) * (1:Mat r) = (Q.l N * Q.q) * (1:Mat r) by simpa only [Matrix.mul_one] using hh
  rw [←K.total,Matrix.mul_sum,Matrix.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [←Matrix.mul_assoc,he,Matrix.mul_assoc]

theorem insert_action {ι : Type} [Fintype ι] (K : Blocks W ι) (h : ∀ j, (K.part j).Traceless N) (j k : ι)
    {A : Mat 3} (he : (K.part k).proj.l N * A = A * (K.part j).proj.l N) :
    N * insert (K.part j) (K.part k) A = insert (K.part j) (K.part k) A * N := by
  simp only [insert,←Matrix.mul_assoc,(h k).lift]
  simp only [Matrix.mul_assoc,quotient_action K h j]
  rw [←Matrix.mul_assoc ((K.part k).proj.l N),he,Matrix.mul_assoc]
end
end ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks
