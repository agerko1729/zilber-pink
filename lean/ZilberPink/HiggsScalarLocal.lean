import ZilberPink.HiggsScalarExtension
import ZilberPink.HiggsScalarMatrix

/-!
# Differentiating regular changes of frame on punctured disks
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Matrix Filter Fuchsian PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
local notation "l" => 𝓝[≠] (0:ℂ)

variable {r : ℕ} {A B : ℂ → Mat r} {f : ℂ → ℂ} {P : Finset ℂ}

def RationalMatrix (A : ℂ → Mat r) : Prop := ∀ i j, Rational (fun t => A t i j)

namespace RationalMatrix

theorem congr (h : RationalMatrix A) (he : B =ᶠ[l] A) : RationalMatrix B :=
  fun i j => (h i j).congr (he.mono fun _ ht => congrArg (fun M : Mat r => M i j) ht)

theorem add (h : RationalMatrix A) (k : RationalMatrix B) : RationalMatrix (fun t => A t + B t) :=
  fun i j => (h i j).add (k i j)

theorem smul (h : Rational f) (k : RationalMatrix A) : RationalMatrix (fun t => f t • A t) :=
  fun i j => h.mul (k i j)

theorem mul (h : RationalMatrix A) (k : RationalMatrix B) : RationalMatrix (fun t => A t * B t) :=
  fun i j => Rational.sum Finset.univ fun a => (h i a).mul (k a j)

theorem det (h : RationalMatrix A) : Rational (fun t => (A t).det) := by
  simp_rw [Matrix.det_apply']
  exact Rational.sum _ fun _ => (Rational.const _).mul (Rational.prod _ fun _ => h _ _)

theorem inv (h : RationalMatrix A) (he : ∀ᶠ t in l, (A t).det ≠ 0) : RationalMatrix (fun t => (A t)⁻¹) := by
  intro i j
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  refine (h.det.inv he).mul (det ?_)
  intro k s
  simp_rw [Matrix.updateRow_apply]
  split
  · exact Rational.const _
  · exact h _ _

theorem first (h : RationalMatrix A) (δ : ArithmeticDerivation) :
    ∃ B, RationalMatrix B ∧ ∀ᶠ t in l, MatrixFirst δ A B t := by
  choose b hb he using fun i j => (h i j).first δ
  refine ⟨fun t i j => b i j t,hb,?_⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (he i))] with t ht
  exact matrix_first ht

theorem smooth (h : RationalMatrix A) : ∀ᶠ t in l, DifferentiableAt ℂ A t := by
  obtain ⟨_,_,he⟩ := h.first 0
  exact he.mono fun _ ht => ht.smooth

theorem deriv (h : RationalMatrix A) : RationalMatrix (_root_.deriv A) :=
  fun i j => (h i j).deriv.congr (h.smooth.mono fun _ ht => (deriv_entry ht _ _).symm)

theorem pullback (h : Regular P A) (hf : Rational f) (he : ∀ᶠ t in l, f t ∉ P) : RationalMatrix (A ∘ f) := by
  obtain ⟨N,q,hq⟩ := h
  have hk : ∀ᶠ t in l, (polePolynomial P ^ N).eval (f t) ≠ 0 := by
    filter_upwards [he] with t ht
    rw [Polynomial.eval_pow,eval_polePolynomial]
    exact pow_ne_zero _ ((poles_ne_zero _ _).mpr ht)
  intro i j
  apply ((hf.eval (q i j)).div (hf.eval _) hk).congr
  filter_upwards [he] with t ht
  simp only [Function.comp_apply,hq _ ht,Polynomial.eval_pow,eval_polePolynomial]

theorem analytic_variation {δ : ArithmeticDerivation} (h : RationalMatrix A) (ha : AnalyticAt ℂ A 0)
    (he : ∀ᶠ t in l, IsAlgebraic ℚ t → δ.mat (A t) = B t) (hb : ∀ᶠ t in l, ContinuousAt B t) :
    ∃ K, AnalyticAt ℂ K 0 ∧ K =ᶠ[l] B := by
  have hh (i j) : ∃ k, AnalyticAt ℂ k 0 ∧ k =ᶠ[l] fun t => B t i j := by
    refine (h i j).analytic_variation (δ := δ) (LogDegree.analytic_entry ha i j) ?_ ?_
    · exact he.mono fun _ ht hu => congrArg (fun M : Mat r => M i j) (ht hu)
    exact hb.mono fun _ ht => (LogDegree.entry i j).continuous.continuousAt.comp ht
  choose k hk he using hh
  refine ⟨fun t i j => k i j t,analytic_entries hk,?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with t ht
  exact Matrix.ext ht

end RationalMatrix
end
end ZilberPink.ArithmeticDerivation
