import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import ZilberPink.TensorPolynomial
import ZilberPink.TensorSpan

/-!
# Detection of a rational group in a single tensor power

Finite generation of the defining ideal gives a common bound on the
tensor degrees needed to read its generators. In every degree at or
above that bound, the span of the group matrices detects membership
in the group among invertible matrices. The identity belongs to this
span, so preservation of the span under left multiplication also
detects membership. The bound may depend on the group.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ} {G : Set (Mat r)}

/-- Hilbert's basis theorem gives finitely many defining equations in GL. -/
theorem RationalGroup.finite_equations (hG : RationalGroup G) :
    ∃ F : Finset (MvPolynomial (Fin r × Fin r) ℚ), ∀ T : Mat r,
      T ∈ G ↔ T.det ≠ 0 ∧ ∀ f ∈ F,
        MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => T ij.1 ij.2) f = 0 := by
  obtain ⟨E, hE⟩ := hG.equations
  have hf : (Ideal.span E).FG := IsNoetherian.noetherian _
  obtain ⟨F, hF⟩ := hf
  refine ⟨F, fun T => ?_⟩
  let K := RingHom.ker (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ)
    (fun ij : Fin r × Fin r => T ij.1 ij.2))
  rw [hE]
  change (T.det ≠ 0 ∧ E ⊆ K) ↔ (T.det ≠ 0 ∧ (F : Set (MvPolynomial (Fin r × Fin r) ℚ)) ⊆ K)
  rw [← Ideal.span_le, ← Ideal.span_le, hF]

namespace Tensor

/-- The threshold is independent of the matrix being tested. -/
theorem mem_iff_act_mem_of_large_degree (hG : RationalGroup G) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ T : Mat r, T.det ≠ 0 → (T ∈ G ↔ act m T ∈ hull m G) := by
  classical
  obtain ⟨F, hF⟩ := hG.finite_equations
  choose d hd using @linear_eval_of_large_degree r
  refine ⟨F.sup d, fun m hm T ht => ⟨act_mem m G, fun h => ?_⟩⟩
  refine (hF T).mpr ⟨ht, fun f hf => ?_⟩
  obtain ⟨L, hL⟩ := hd f m ((Finset.le_sup hf).trans hm)
  have hk : hull m G ≤ L.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨S, hs, rfl⟩
    change L (act m S) = 0
    rw [hL]
    exact ((hF S).mp hs).2 f hf
  rw [← hL]
  exact hk h

/-- A common threshold for membership in the span and preservation of
the span. For the reverse implication it suffices to test the identity. -/
theorem exists_detector (hG : RationalGroup G) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ T : Mat r,
      (T.det ≠ 0 → (T ∈ G ↔ act m T ∈ hull m G)) ∧
      (T ∈ G ↔ T.det ≠ 0 ∧ ∀ X ∈ hull m G, act m T * X ∈ hull m G) := by
  obtain ⟨n, hn⟩ := mem_iff_act_mem_of_large_degree hG
  refine ⟨n, fun m hm T => ⟨hn m hm T, ?_, ?_⟩⟩
  · exact fun ht => ⟨hG.det_ne ht, fun _ hx => invariant m G hG ht hx⟩
  · rintro ⟨ht, h⟩
    apply (hn m hm T ht).mpr
    simpa only [act_one, mul_one] using h _ (act_mem m G hG.one_mem)

end Tensor
end ZilberPink.Coordinates
