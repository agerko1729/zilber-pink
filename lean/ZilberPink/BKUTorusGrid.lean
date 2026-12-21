import Mathlib.Algebra.MvPolynomial.Funext
import ZilberPink.FrameClosure
import ZilberPink.SplitTorus

/-!
# Zariski density of a grid in the parameter space of a torus product

The two parameters of each split operator are polynomial functions.
Away from their zeros, the entries of the product are fractions of
polynomials. A relation on the integer grid holds on this whole open set.
-/

namespace ZilberPink.Coordinates.RankZeroTorus

open MvPolynomial Set
noncomputable section

variable {ι : Type} {D : MvPolynomial ι ℂ}

def Fraction (D : MvPolynomial ι ℂ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ p q : MvPolynomial ι ℂ, ∀ x, eval x D ≠ 0 → eval x q ≠ 0 ∧ f x = eval x p / eval x q

namespace Fraction

variable {f g : (ι → ℂ) → ℂ}

theorem const (c : ℂ) : Fraction D (fun _ => c) := ⟨C c,1,by simp⟩

theorem zpow (p : MvPolynomial ι ℂ) (hp : ∀ x, eval x D ≠ 0 → eval x p ≠ 0) (k : ℤ) :
    Fraction D (fun x => eval x p ^ k) := by
  cases k with
  | ofNat n => exact ⟨p^n,1,by simp⟩
  | negSucc n =>
    refine ⟨1,p^(n+1),fun x hx => ?_⟩
    simp [hp x hx,zpow_negSucc]

theorem add (hf : Fraction D f) (hg : Fraction D g) : Fraction D (fun x => f x + g x) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨s,t,hs⟩ := hg
  refine ⟨p*t+q*s,q*t,fun x hx => ?_⟩
  obtain ⟨hq,he⟩ := hp x hx
  obtain ⟨ht,he'⟩ := hs x hx
  simp only [map_mul,map_add,he,he']
  exact ⟨mul_ne_zero hq ht,div_add_div _ _ hq ht⟩

theorem mul (hf : Fraction D f) (hg : Fraction D g) : Fraction D (fun x => f x * g x) := by
  obtain ⟨p,q,hp⟩ := hf
  obtain ⟨s,t,hs⟩ := hg
  refine ⟨p*s,q*t,fun x hx => ?_⟩
  obtain ⟨hq,he⟩ := hp x hx
  obtain ⟨ht,he'⟩ := hs x hx
  simp only [map_mul,he,he']
  exact ⟨mul_ne_zero hq ht,div_mul_div_comm _ _ _ _⟩

theorem sum {κ : Type} (s : Finset κ) {f : κ → (ι → ℂ) → ℂ} (h : ∀ i, Fraction D (f i)) :
    Fraction D (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (D:=D) 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem polynomial {κ : Type} {f : (ι → ℂ) → κ → ℂ} (h : ∀ i, Fraction D (fun x => f x i))
    (p : MvPolynomial κ ℂ) : Fraction D (fun x => eval (f x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using const (D:=D) c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,eval_X] using hp.mul (h i)

theorem zero_of_grid (hf : Fraction D f)
    (hg : ∀ x, (∀ i, ∃ n : ℤ, (n:ℂ) = x i) → eval x D ≠ 0 → f x = 0)
    (x : ι → ℂ) (hx : eval x D ≠ 0) : f x = 0 := by
  obtain ⟨p,q,h⟩ := hf
  let S := range (fun c : ℤ => (c:ℂ))
  have hs : S.Infinite := infinite_range_of_injective Int.cast_injective
  have he : D*p = 0 := by
    apply MvPolynomial.funext_set (fun _ => S) (fun _ => hs)
    intro y hy
    rw [map_mul,map_zero]
    by_cases hn : eval y D = 0
    · rw [hn,zero_mul]
    obtain ⟨hq,hy'⟩ := h y hn
    have hh := hg y (fun i => hy i (mem_univ i)) hn
    rw [hy',div_eq_zero_iff] at hh
    rw [hh.resolve_right hq,mul_zero]
  have ht := congrArg (eval x) he
  rw [map_mul,map_zero,mul_eq_zero] at ht
  rw [(h x hx).2,ht.resolve_left hx,zero_div]

variable {r : ℕ}

theorem split (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (p q : MvPolynomial ι ℂ)
    (hp : ∀ x, eval x D ≠ 0 → eval x p ≠ 0) (hq : ∀ x, eval x D ≠ 0 → eval x q ≠ 0)
    (i j : Fin r) : Fraction D (fun x => splitOperator w a B (eval x p) (eval x q) i j) := by
  change Fraction D (fun x => SplitAnalytic.op a B (fun k => eval x p^k * eval x q^(w-k)) i j)
  simp_rw [SplitAnalytic.op_entry]
  exact sum Finset.univ fun k => ((zpow p hp _).mul (zpow q hq _)).mul (const _)

theorem list_product {κ : Type} {f : κ → (ι → ℂ) → Mat r} (l : List κ)
    (h : ∀ k ∈ l, ∀ i j, Fraction D (fun x => f k x i j)) (i j : Fin r) :
    Fraction D (fun x => (l.map (fun k => f k x)).prod i j) := by
  induction l generalizing i j with
  | nil => exact const _
  | cons k l ih =>
    simp only [List.map_cons,List.prod_cons,Matrix.mul_apply]
    exact sum Finset.univ fun a =>
      (h k (List.mem_cons_self ..) i a).mul (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) a j)

end Fraction
end
end ZilberPink.Coordinates.RankZeroTorus
