import ZilberPink.HiggsScalarFirst
import ZilberPink.AlgebraicScalarDensity

/-!
# Rational germs on a punctured disk
-/

namespace ZilberPink.ArithmeticDerivation

open Filter
open scoped Topology
noncomputable section

local notation "l" => 𝓝[≠] (0:ℂ)

def Rational (f : ℂ → ℂ) : Prop :=
  ∃ a b : Polynomial ℂ, ∀ᶠ t in l, b.eval t ≠ 0 ∧ f t = a.eval t / b.eval t

namespace Rational

variable {f g : ℂ → ℂ}

theorem congr (hf : Rational f) (h : g =ᶠ[l] f) : Rational g := by
  obtain ⟨a,b,he⟩ := hf
  exact ⟨a,b,(he.and h).mono fun _ ht => ⟨ht.1.1,ht.2.trans ht.1.2⟩⟩

theorem polynomial (a : Polynomial ℂ) : Rational (fun t => a.eval t) :=
  ⟨a,1,.of_forall fun _ => by simp⟩

theorem const (a : ℂ) : Rational (fun _ => a) := by simpa using polynomial (Polynomial.C a)
theorem identity : Rational (fun t => t) := by simpa using polynomial Polynomial.X

theorem mul (hf : Rational f) (hg : Rational g) : Rational (fun t => f t * g t) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨u,v,k⟩ := hg
  refine ⟨a*u,b*v,?_⟩
  filter_upwards [h,k] with t ht hu
  simp only [Polynomial.eval_mul,ht.2,hu.2,div_mul_div_comm]
  exact ⟨mul_ne_zero ht.1 hu.1,True.intro⟩

theorem add (hf : Rational f) (hg : Rational g) : Rational (fun t => f t + g t) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨u,v,k⟩ := hg
  refine ⟨a*v+b*u,b*v,?_⟩
  filter_upwards [h,k] with t ht hu
  simp only [Polynomial.eval_mul,Polynomial.eval_add,ht.2,hu.2]
  exact ⟨mul_ne_zero ht.1 hu.1,div_add_div _ _ ht.1 hu.1⟩

theorem neg (hf : Rational f) : Rational (fun t => -f t) := by simpa using (const (-1)).mul hf

theorem sub (hf : Rational f) (hg : Rational g) : Rational (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Rational f) (n : ℕ) : Rational (fun t => (f t)^n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem inv (hf : Rational f) (hn : ∀ᶠ t in l, f t ≠ 0) : Rational (fun t => (f t)⁻¹) := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨b,a,?_⟩
  filter_upwards [h,hn] with t ht hh
  rw [ht.2] at hh
  exact ⟨(div_ne_zero_iff.mp hh).1,by rw [ht.2,inv_div]⟩

theorem div (hf : Rational f) (hg : Rational g) (hn : ∀ᶠ t in l, g t ≠ 0) :
    Rational (fun t => f t / g t) := by simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

theorem sum {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i, Rational (f i)) :
    Rational (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem prod {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i, Rational (f i)) :
    Rational (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

theorem eval (hf : Rational f) (p : Polynomial ℂ) : Rational (fun t => p.eval (f t)) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact sum _ fun i => (const _).mul (hf.pow i)

theorem near {P : ℂ → Prop} (h : ∀ᶠ t in l, P t) : ∀ᶠ t in l, ∀ᶠ s in 𝓝 t, P s := by
  have he := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp h)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
  exact (ht.and (eventually_ne_nhds (show t ≠ 0 from hn))).mono fun _ hs => hs.1 hs.2

theorem first (hf : Rational f) (δ : ArithmeticDerivation) :
    ∃ F, Rational F ∧ ∀ᶠ t in l, First δ f F t := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨s,hs⟩ := δ.exists_first_ratio a b
  refine ⟨fun t => s.eval t / (b.eval t)^2,(polynomial _).div ((polynomial _).pow _) (h.mono fun _ ht => pow_ne_zero _ ht.1),?_⟩
  filter_upwards [near h] with t ht
  exact (hs t ht.self_of_nhds.1).congr (ht.mono fun _ hk => hk.2) .rfl

theorem deriv (hf : Rational f) : Rational (_root_.deriv f) := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a.derivative*b-a*b.derivative,b^2,?_⟩
  filter_upwards [near h] with t ht
  have hn := ht.self_of_nhds.1
  have hd := ((a.hasDerivAt t).fun_div (b.hasDerivAt t) hn).congr_of_eventuallyEq (ht.mono fun _ hk => hk.2)
  simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_mul]
  exact ⟨pow_ne_zero _ hn,hd.deriv⟩

end Rational
end
end ZilberPink.ArithmeticDerivation
