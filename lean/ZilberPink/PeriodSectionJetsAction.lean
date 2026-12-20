import ZilberPink.PeriodSectionJetsSpace
import ZilberPink.GaugePolynomialSampling

/-!
# Comparing two spaces of section jets

Equality of the two marked spaces at the sample points
gives a polynomial comparison and its inverse there. The
first derivatives give the horizontal equations at those
same points.
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag DiskFlow
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {S : Finset ℂ} {a : Fin r → ℤ} {A B T U : ℂ → Mat r} {Q R : PolMat r} {z : ℂ}

theorem first_one (A : ℂ → Mat r) (z : ℂ) : first A 1 z = -A z := by
  have h := hasDerivAt_evaluate (1 : PolMat r) z
  rw [show evaluate (1 : PolMat r) = (fun _ => 1) from funext eval_one] at h
  rw [first,h.unique (hasDerivAt_const _ _),eval_one,mul_one,zero_sub]

theorem first_mul (h : Between A B (evaluate Q) z) (R : PolMat r) :
    first B (Q*R) z = evaluate Q z * first A R z := by
  have hh := hasDerivAt_evaluate (Q*R) z
  rw [show evaluate (Q*R) = (fun z => evaluate Q z * evaluate R z) from funext (evaluate_mul Q R)] at hh
  rw [first,hh.unique (h.fun_mul (hasDerivAt_evaluate R z)),evaluate_mul,first]
  simp only [sub_mul,mul_sub,mul_assoc]
  abel

theorem record_eq : record S A T Q = record S B U R ↔ ∀ z ∈ S,
    T z * evaluate Q z = U z * evaluate R z ∧ T z * first A Q z = U z * first B R z := by
  constructor
  · intro h z hz
    exact ⟨Matrix.ext fun i j => congrFun h (⟨z,hz⟩,false,i,j),
      Matrix.ext fun i j => congrFun h (⟨z,hz⟩,true,i,j)⟩
  intro h
  funext ⟨z,k,i,j⟩
  cases k
  · exact congrArg (fun W : Mat r => W i j) (h _ z.property).1
  exact congrArg (fun W : Mat r => W i j) (h _ z.property).2

theorem space_le_of_comparison (hq : Q ∈ sections a)
    (h : ∀ z ∈ S, Between A B (evaluate Q) z ∧ U z * evaluate Q z = T z) :
    space S a A T ≤ space S a B U := by
  rintro _ ⟨R,hr,rfl⟩
  refine ⟨Q*R,mul_mem hq hr,record_eq.mpr fun z hz => ?_⟩
  rw [evaluate_mul,first_mul (h z hz).1,← mul_assoc,← mul_assoc,(h z hz).2]
  exact ⟨rfl,rfl⟩

theorem comparison_of_space_le (hu : ∀ z ∈ S, (U z).det ≠ 0) (he : space S a A T ≤ space S a B U) :
    ∃ Q ∈ sections a, ∀ z ∈ S, Between A B (evaluate Q) z ∧ U z * evaluate Q z = T z := by
  obtain ⟨Q,hq,h⟩ := he (show record S A T 1 ∈ space S a A T from ⟨1,one_mem a,rfl⟩)
  refine ⟨Q,hq,fun z hz => ?_⟩
  obtain ⟨hk,ht⟩ := record_eq.mp h z hz
  rw [eval_one,mul_one] at hk
  refine ⟨(hasDerivAt_evaluate Q z).congr_deriv ?_,hk⟩
  rw [first_one,first,← hk,mul_assoc] at ht
  have hh := congrArg (fun C : Mat r => (U z)⁻¹*C) ht
  simp only [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hu z hz)),mul_neg] at hh
  rw [sub_eq_iff_eq_add] at hh
  rw [hh]
  abel

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
