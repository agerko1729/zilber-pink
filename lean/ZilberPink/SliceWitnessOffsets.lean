import ZilberPink.ParallelSlices

/-!
# Algebraic tests covering every admissible complex offset
-/

namespace ZilberPink.PathCover.ParallelSlices

open Coordinates PolynomialOpen PrimeChart.ArithmeticProjection Set Function Topology Filter
noncomputable section

variable {d : ℕ} {p : Poly (d+1)} (A : ParallelSlices p)

theorem arithmetic_guards :
    ∃ E : Finset (Poly d), (∀ q ∈ E, Algebraic q) ∧
      (∀ x ∈ A.offsets, ∃ q ∈ E, MvPolynomial.eval x q ≠ 0) ∧
      ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∃ q ∈ E, MvPolynomial.eval x q ≠ 0) → x ∈ A.offsets := by
  classical
  let S := {w | (∀ i, IsAlgebraic ℚ (w i)) ∧ MvPolynomial.eval w A.q = 0}
  have hs : Invariant S := by
    intro σ w hw
    rw [show σ ∘ w = w from funext fun i => σ.fix (hw.1 i)]
    exact hw
  let D : Set (Poly d) := {q | Algebraic q ∧ ∀ w ∈ S, MvPolynomial.eval w q = 0}
  obtain ⟨E,hE,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset D).mp
    (IsNoetherian.noetherian (Ideal.span D))
  refine ⟨E,fun q hq => (hE hq).1,?_,?_⟩
  · intro w hw
    obtain ⟨q,hq,hq',hn⟩ := hs.separator (fun _ h => h.2) hw
    by_contra! hz
    have hh : Ideal.span D ≤ RingHom.ker (MvPolynomial.eval w) := by
      rw [show Ideal.span D = Ideal.span (E : Set (Poly d)) from he,Ideal.span_le]
      exact hz
    exact hn (hh (Ideal.subset_span ⟨hq,hq'⟩))
  rintro x hx ⟨q,hq,hn⟩ he
  exact hn ((hE hq).2 _ ⟨hx,he⟩)

theorem arithmetic_guard (I : Ultrafilter ℕ) (a : ℕ → A.offsets) :
    ∃ q : Poly d, Algebraic q ∧ (∀ᶠ k in (I : Filter ℕ), MvPolynomial.eval (a k).val q ≠ 0) ∧
      ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → MvPolynomial.eval x q ≠ 0 → x ∈ A.offsets := by
  obtain ⟨E,hE,he,ha⟩ := A.arithmetic_guards
  have h : ∀ᶠ k in (I : Filter ℕ), ∃ q : E, MvPolynomial.eval (a k).val q.val ≠ 0 := by
    refine .of_forall fun k => ?_
    obtain ⟨q,hq,hn⟩ := he _ (a k).property
    exact ⟨⟨q,hq⟩,hn⟩
  obtain ⟨⟨q,hq⟩,hh⟩ := Ultrafilter.eventually_exists_iff.mp h
  exact ⟨q,hE q hq,hh,fun x hx hn => ha x hx ⟨q,hq,hn⟩⟩

end
end ZilberPink.PathCover.ParallelSlices
