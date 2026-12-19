import ZilberPink.CMSeries
import Mathlib.Algebra.CharP.Lemmas

/-!
# Frobenius congruences between integral cusp expansions
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace CM

variable {X : Type} (l : Filter X) (q : X → ℂ) (p : ℕ)

def seriesRing : Subring (X → ℂ) where
  carrier := {f | Expansion l q f}
  mul_mem' := Expansion.mul
  add_mem' := Expansion.add
  neg_mem' := Expansion.neg
  one_mem' := Expansion.const O.one_mem
  zero_mem' := Expansion.const O.zero_mem

def error (f g : X → ℂ) (x : X) : ℂ := (f x ^ p - g x) / p

/-- The difference has all coefficients divisible by the prime. -/
structure Frob (f g : X → ℂ) : Prop where
  left : Expansion l q f
  right : Expansion l q g
  err : Expansion l q (error p f g)

variable {l q p} {f g u v : X → ℂ}

namespace Frob

theorem self (h : Expansion l q f) (p : ℕ) : Frob l q p f (fun z => f z ^ p) :=
  ⟨h,h.pow p,(Expansion.const O.zero_mem).congr' (.of_forall fun _ => by simp [error])⟩

theorem one : Frob l q p (fun _ => 1) (fun _ => 1) := by
  simpa only [one_pow] using self (Expansion.const (l := l) (q := q) O.one_mem) p

theorem mul (h : Frob l q p f g) (k : Frob l q p u v) :
    Frob l q p (fun z => f z * u z) (fun z => g z * v z) := by
  refine ⟨h.left.mul k.left,h.right.mul k.right,?_⟩
  refine ((h.err.mul (k.left.pow p)).add (h.right.mul k.err)).congr' (.of_forall fun z => ?_)
  simp only [error,mul_pow]
  ring

theorem add (h : Frob l q p f g) (k : Frob l q p u v) (hp : p.Prime) :
    Frob l q p (fun z => f z + u z) (fun z => g z + v z) := by
  let a : seriesRing l q := ⟨f,h.left⟩
  let b : seriesRing l q := ⟨u,k.left⟩
  obtain ⟨r,hr⟩ := (Commute.all a b).exists_add_pow_prime_eq hp
  have hR : Expansion l q r.val := r.property
  refine ⟨h.left.add k.left,h.right.add k.right,?_⟩
  refine ((h.err.add k.err).add ((h.left.mul k.left).mul hR)).congr' (.of_forall fun z => ?_)
  have hh := congrArg (fun u : seriesRing l q => u.val z) hr
  change (f z + u z)^p = f z ^ p + u z ^ p + (p : ℂ)*f z*u z*r.val z at hh
  simp only [error,hh]
  have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp
  ring

theorem sub (h : Frob l q p f g) (k : Frob l q p u v) (hp : p.Prime) (ho : Odd p) :
    Frob l q p (fun z => f z - u z) (fun z => g z - v z) := by
  have hn : Frob l q p (fun z => -u z) (fun z => -v z) :=
    ⟨k.left.neg,k.right.neg,k.err.neg.congr' (.of_forall fun z => by simp only [error,ho.neg_pow]; ring)⟩
  simpa only [sub_eq_add_neg] using h.add hn hp

end Frob

end CM
end
end ZilberPink.Legendre
