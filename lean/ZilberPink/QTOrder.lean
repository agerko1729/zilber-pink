import ZilberPink.QTCoefficient
import ZilberPink.QPArc
import Mathlib.Analysis.Analytic.Order

/-!
# Relative vanishing order and separation

The multiplicity hypothesis involves the degree of a polynomial
and the order of its restriction to the trajectory. Density over
the algebraic numbers rules out identically vanishing restrictions
for tests that are nonzero somewhere on the given affine locus.
-/

namespace ZilberPink.Separation

open Filter MvPolynomial
open scoped Topology

variable {d n : ℕ} {S : Set (Fin d → ℂ)} {A : PolyField n} {γ : ℂ → Fin n → ℂ}

def GermDense (S : Set (Fin d → ℂ)) (u : ℂ → Fin d → ℂ) : Prop :=
  ∀ p : MvPolynomial (Fin d) ℂ, (∀ j, IsAlgebraic ℚ (p.coeff j)) →
    (∀ᶠ z in 𝓝 0, eval (u z) p = 0) → ∀ x ∈ S, eval x p = 0

def MultiplicityBound (γ : ℂ → Fin n → ℂ) : Prop :=
  ∃ C a : ℕ, ∀ p : MvPolynomial (Fin n) ℂ,
    analyticOrderAt (fun z => eval (γ z) p) 0 ≠ ⊤ →
    analyticOrderAt (fun z => eval (γ z) p) 0 ≤ (↑(C*(p.totalDegree+1)^a) : ℕ∞)

def TestOrderBound (S : Set (Fin d → ℂ)) (u : ℂ → Fin d → ℂ) : Prop :=
  ∃ b : ℕ, ∀ᶠ k in atTop, ∀ p ∈ affineTests d k, (∃ x ∈ S, eval x p ≠ 0) →
    analyticOrderAt (fun z => eval (u z) p) 0 ≤ (↑(k^b) : ℕ∞)

theorem MultiplicityBound.testOrderBound (hm : MultiplicityBound γ) (e : Fin d → Fin n)
    (he : GermDense S (fun z => γ z ∘ e)) : TestOrderBound S (fun z => γ z ∘ e) := by
  obtain ⟨C,a,hm⟩ := hm
  refine ⟨1+2*a,?_⟩
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop 3] with k hC hk p hp hn
  have ha : ∀ j, IsAlgebraic ℚ (p.coeff j) := by
    obtain ⟨K,hK,hF,σ,q,_,_,_,rfl⟩ := hp
    letI := hK
    letI := hF
    exact Chow.algebraic_numberField_map σ q
  have ht : analyticOrderAt (fun z => eval (γ z) (rename e p)) 0 ≠ ⊤ := by
    intro h
    obtain ⟨x,hx,hx'⟩ := hn
    apply hx'
    apply he p ha _ x hx
    simpa only [eval_rename] using analyticOrderAt_eq_top.mp h
  have hdeg : (rename e p).totalDegree ≤ 2*k :=
    (totalDegree_rename_le e p).trans (Precision.degree_le_of_test (affineTests_subset _ _ hp))
  have hcost : C * ((rename e p).totalDegree+1)^a ≤ k^(1+2*a) := by
    rw [pow_add,pow_one,pow_mul]
    exact Nat.mul_le_mul hC (Nat.pow_le_pow_left (by nlinarith) _)
  have hh := hm (rename e p) ht
  simp only [eval_rename] at hh
  exact hh.trans (by exact_mod_cast hcost)

private theorem exists_derivative {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    {m : ℕ} (ho : analyticOrderAt f 0 ≤ (m : ℕ∞)) :
    ∃ v ≤ m, iteratedDeriv v f 0 ≠ 0 := by
  by_contra! h
  have hh : (↑(m+1) : ℕ∞) ≤ analyticOrderAt f 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr fun i hi => h i (by omega)
  have : m+1 ≤ m := by exact_mod_cast hh.trans ho
  omega

theorem Follows.testJetBound (h : Follows γ A) (hA : ∀ i j, IsAlgebraic ℚ ((A i).coeff j))
    (hx : ∀ i, IsAlgebraic ℚ (γ 0 i)) (e : Fin d → Fin n)
    (ho : TestOrderBound S (fun z => γ z ∘ e)) : TestJetBound S (fun z => γ z ∘ e) := by
  obtain ⟨b,hb⟩ := ho
  obtain ⟨c,hbc,hc⟩ := h.taylor_lower hA hx e b
  refine ⟨c,?_⟩
  filter_upwards [hb,hc,eventually_ge_atTop 1] with k ho hl hk p hp hn
  have ha : AnalyticAt ℂ (fun t => eval (γ t ∘ e) p) 0 :=
    AnalyticAt.aeval_mvPolynomial (fun i => analyticAt_pi_iff.mp h.1 (e i)) p
  obtain ⟨v,hv,he⟩ := exists_derivative ha (ho p hp hn)
  exact ⟨v,hv.trans (Nat.pow_le_pow_right hk hbc),hl p hp v hv he⟩

end ZilberPink.Separation
