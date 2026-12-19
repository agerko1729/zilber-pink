import ZilberPink.ArithmeticFrameFunctions
import ZilberPink.ArithmeticFrameEvaluation
import ZilberPink.LieDescentScalar
import Mathlib.Algebra.Polynomial.Lifts

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover PathCover
variable {P : Finset ℂ} {n : ℕ} (M : Model P n) [Nonempty M.Ω]

private theorem index_nonempty : Nonempty M.S.I := by
  obtain ⟨x⟩ := ‹Nonempty M.Ω›
  obtain ⟨i,_⟩ := M.S.list_surj (rfl : M.π x = M.π x)
  exact ⟨i⟩

theorem projects : Surjective M.π := fun t =>
  ⟨_,M.S.list_proj t (index_nonempty M).some⟩

theorem detects : Detects (evaluate M) := by
  intro a ha
  by_contra! h
  have hz : a.map inc = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine P.finite_toSet.infinite_compl.mono fun t ht => ?_
    obtain ⟨x,hx⟩ := projects M ⟨t,ht⟩
    have he : (M.π x).val = t := congrArg Subtype.val hx
    change (a.map inc).eval t = 0
    rw [← he,Polynomial.eval_map]
    exact h x
  exact ha (Polynomial.map_injective inc inc.injective (hz.trans (by simp)))

variable {M} (h : M.IsArithmetic)

theorem algebraic_punctures (h : M.IsArithmetic) (z : ℂ) (hz : z ∈ P) : IsAlgebraic ℚ z := by
  apply algebraic_of_finite_orbit
  refine P.finite_toSet.subset ?_
  rintro _ ⟨σ,rfl⟩
  by_contra hn
  obtain ⟨x,hx⟩ := projects M ⟨σ z,hn⟩
  have he := (h.conjugate σ.symm).proj x
  have ht := (M.π ((h.conjugate σ.symm).map x)).property
  rw [he,hx] at ht
  exact ht (by simpa using hz)

/-- A controlled arithmetic function constant along fibers descends to
a polynomial over the algebraic numbers. -/
theorem Good.descends {h : M.IsArithmetic} {f : M.Ω → ℂ} (hf : Good h f)
    (hc : ∀ x y, M.π x = M.π y → f x = f y) : ∃ a : Ring, ∀ x, evaluate M x a = f x := by
  haveI := index_nonempty M
  obtain ⟨q,hq⟩ := M.S.trace_polynomial hf.controlled
  let r := q * Polynomial.C (Fintype.card M.S.I:ℂ)⁻¹
  have he (x : M.Ω) : r.eval (M.π x).val = f x := by
    have hn : (Fintype.card M.S.I:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have ht (i) := hc _ x (M.S.list_proj (M.π x) i)
    simp only [r,Polynomial.eval_mul,Polynomial.eval_C,hq,ht,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
  have hr : ∀ k, IsAlgebraic ℚ (r.coeff k) := by
    refine Fuchsian.algebraic_coefficients_of_equivariant (algebraic_punctures h) ?_
    intro σ t ht
    obtain ⟨x,hx⟩ := projects M ⟨t,ht⟩
    have h₁ : (M.π x).val = t := congrArg Subtype.val hx
    have h₂ : (M.π ((h.conjugate σ).map x)).val = σ t := (h.conjugate σ).proj x |>.trans (congrArg σ h₁)
    rw [← h₂,he,hf.action,← h₁,he]
  obtain ⟨a,ha⟩ := (Polynomial.mem_lifts r (f := inc)).mp ((Polynomial.lifts_iff_coeff_lifts r).mpr
    (fun k => ⟨⟨_,mem_algebraicClosure_iff.mpr (hr k)⟩,rfl⟩))
  refine ⟨a,fun x => ?_⟩
  change a.eval₂ inc _ = _
  rw [← Polynomial.eval_map,ha,he]

end
end ZilberPink.ArithmeticFrame
