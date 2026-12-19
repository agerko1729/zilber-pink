import ZilberPink.CMFrobenius

/-!
# Products and inversion of pairs satisfying a Frobenius congruence
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace CM

namespace Frob

variable {X : Type} {l : Filter X} {q f g : X → ℂ} {p : ℕ}

theorem nat (hp : p.Prime) (n : ℕ) : Frob l q p (fun _ => (n : ℂ)) (fun _ => (n : ℂ)) := by
  induction n with
  | zero => simpa [hp.ne_zero] using self (Expansion.const (l := l) (q := q) O.zero_mem) p
  | succ n ih => simpa only [Nat.cast_succ] using ih.add one hp

theorem pow (h : Frob l q p f g) (k : ℕ) : Frob l q p (fun z => f z ^ k) (fun z => g z ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (one : Frob l q p _ _)
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem prod {I : Type} {u v : I → X → ℂ} (h : ∀ i, Frob l q p (u i) (v i)) (s : Finset I) :
    Frob l q p (fun z => ∏ i ∈ s, u i z) (fun z => ∏ i ∈ s, v i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (one : Frob l q p _ _)
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem inv [l.NeBot] (h : Frob l q p f g) (hp : p ≠ 0)
    (hf : Tendsto f l (𝓝 1)) (hg : Tendsto g l (𝓝 1)) :
    Frob l q p (fun z => (f z)⁻¹) (fun z => (g z)⁻¹) := by
  have h₁ := h.left.inv hf one_ne_zero (by simp)
  have h₂ := h.right.inv hg one_ne_zero (by simp)
  refine ⟨h₁,h₂,((h.err.neg.mul (h₁.pow p)).mul h₂).congr' ?_⟩
  filter_upwards [hf.eventually_ne one_ne_zero,hg.eventually_ne one_ne_zero] with x hx hy
  have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp only [error,inv_pow]
  field_simp
  ring

end Frob

end CM
end
end ZilberPink.Legendre
