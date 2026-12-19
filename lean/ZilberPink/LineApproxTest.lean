import ZilberPink.FineObstruction
import ZilberPink.IntegralLowHeight
import ZilberPink.LineApproxSize
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Arithmetic separation for integer polynomials of small Mahler measure
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Filter Metric Coordinates
open scoped Topology

private def test (K : Type) [Field K] (f : Polynomial ℤ) : MvPolynomial (Fin 1) K :=
  (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm (f.map (Int.castRingHom K))

private theorem coeff_test (K : Type) [Field K] (f : Polynomial ℤ) (e : Fin 1 →₀ ℕ) :
    (test K f).coeff e = (f.coeff (e 0) : K) := by
  rw [test,MvPolynomial.coeff_uniqueAlgEquiv_symm,coeff_map]
  rfl

private theorem eval_test (t : Vec 1) (f : Polynomial ℤ) :
    MvPolynomial.eval t (test ℂ f) = (poly f).eval (t 0) := by
  exact MvPolynomial.eval₂_uniqueAlgEquiv_symm (φ := RingHom.id ℂ) (a:=t) (f:=poly f)

private theorem degree_test (f : Polynomial ℤ) : (test ℚ f).totalDegree ≤ f.natDegree := by
  apply Finset.sup_le
  intro e he
  have h := MvPolynomial.mem_support_iff.mp he
  rw [coeff_test] at h
  have hn : f.coeff (e 0) ≠ 0 := by exact_mod_cast h
  rw [Finsupp.unique_single e]
  simpa using le_natDegree_of_ne_zero hn

private theorem mem_tests {f : Polynomial ℤ} (hf : f ≠ 0) {i : ℕ} (hi : 0 < i) (h : 2*size f ≤ i) :
    test ℂ f ∈ tests (Fin 1) i := by
  have hd : (f.natDegree:ℝ) ≤ i := by linarith [degree_le_size hf,size_nonneg hf]
  refine ⟨ℚ,inferInstance,inferInstance,algebraMap ℚ ℂ,test ℚ f,by simpa using hi,
    (degree_test f).trans (Nat.cast_le.mp hd),?_,?_⟩
  · intro e
    rw [coeff_test,logHeight_intCast,Module.finrank_self,Nat.cast_one,mul_one]
    have hb : ‖(f.coeff (e 0):ℂ)‖ ≤ Real.exp (size f) := by
      simpa [poly] using coeff_le_exp hf (e 0)
    have hh := Real.log_le_log (show 0 < max ‖(f.coeff (e 0):ℂ)‖ 1 by positivity)
      (max_le hb (Real.one_le_exp_iff.mpr (size_nonneg hf)))
    rw [Real.log_exp] at hh
    nlinarith only [hh,h,Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) i]
  · ext e
    simp only [MvPolynomial.coeff_map,coeff_test,map_intCast]

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g r : ℝ} {x : ℕ → Vec 1}

theorem exists_uniform_threshold (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hr : g < r) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ a in (L : Filter ℕ), ∀ (i : ℕ), 0 < i → i^m ≤ u a →
      ∀ f : Polynomial ℤ, f ≠ 0 → 2*size f ≤ i →
        ∀ y ∈ ball (x a) (fineRadius u r a), Real.exp (-(u a:ℝ)^r) < ‖(poly f).eval (y 0)‖ := by
  obtain ⟨m,hm,h⟩ := hi.power_separation hu hm hr hr
  refine ⟨m,hm,?_⟩
  filter_upwards [h] with a ha i hi he f hf h y hy
  let e := Finsupp.single (0 : Fin 1) f.natDegree
  have hb : 1 ≤ ‖(test ℂ f).coeff e‖ := by
    rw [coeff_test,show e 0 = f.natDegree from Finsupp.single_eq_same]
    exact int_norm (leadingCoeff_ne_zero.mpr hf)
  have hn : test ℂ f ≠ 0 := by
    intro h'
    norm_num [h'] at hb
  have ht := ha i he _ (mem_tests hf hi h) hn y hy e
  rw [eval_test] at ht
  exact (le_mul_of_one_le_right (Real.exp_pos _).le hb).trans_lt ht

theorem exists_threshold (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hr : g < r) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ a in (L : Filter ℕ), ∀ (i : ℕ), 0 < i → i^m ≤ u a →
      ∀ f : Polynomial ℤ, f ≠ 0 → 2*size f ≤ i → Real.exp (-(u a:ℝ)^r) < ‖(poly f).eval (x a 0)‖ := by
  obtain ⟨m,hm,h⟩ := exists_uniform_threshold hu hm hi hr
  refine ⟨m,hm,?_⟩
  filter_upwards [h] with a h i hi he f hf hh
  exact h i hi he f hf hh _ (mem_ball_self (Real.exp_pos _))

end
end ZilberPink.Precision.LineApprox
