import Mathlib.RingTheory.Localization.Integer
import ZilberPink.FixedSpan
import ZilberPink.ComplexRational

/-!
# Integral vectors spanning a descended subspace

Each vector may be cleared of its own denominators. The resulting
basis is a complex basis whose entries are integers. No assertion is
made that it is a basis of the saturated integer lattice.
-/

namespace ZilberPink.FixedSpan

variable {I J : Type}

/-- Entrywise integrality with respect to the given basis. -/
def Integral (v : Matrix I J ℂ) : Prop := ∀ i j, ∃ t : ℤ, (t : ℂ) = v i j

variable [Fintype I] [Fintype J]

theorem clear {v : Matrix I J ℂ} (h : ∀ i j, ∃ t : ℚ, (t : ℂ) = v i j) :
    ∃ a : ℂ, a ≠ 0 ∧ Integral (a • v) := by
  choose q hq using h
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun z : I × J => q z.1 z.2)
  have hn : (d : ℤ) ≠ 0 := nonZeroDivisors.ne_zero d.property
  refine ⟨((d : ℤ) : ℂ), by exact_mod_cast hn, ?_⟩
  intro i j
  obtain ⟨k, hk⟩ := hd (i, j)
  have he : (k : ℚ) = (d : ℤ) * q i j := by simpa [zsmul_eq_mul] using hk
  refine ⟨k, ?_⟩
  change (k : ℂ) = ((d : ℤ) : ℂ) * v i j
  rw [← hq]
  exact_mod_cast he

theorem integral_basis (U : Submodule ℂ (Matrix I J ℂ))
    (hU : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → v.map σ ∈ U) :
    ∃ k : ℕ, ∃ b : Fin k → Matrix I J ℂ, LinearIndependent ℂ b ∧
      Submodule.span ℂ (Set.range b) = U ∧ ∀ i, Integral (b i) := by
  let S := {v | v ∈ U ∧ Integral v}
  have he : Submodule.span ℂ S = U := by
    refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.1)) ?_
    rw [← span_fixed U hU]
    refine Submodule.span_le.mpr ?_
    rintro v ⟨hv, hf⟩
    have hr (i j) : ∃ q : ℚ, (q : ℂ) = v i j :=
      rational_of_fixed (fun σ => congrFun (congrFun (hf σ) i) j)
    obtain ⟨a, ha, hi⟩ := clear hr
    have h : a • v ∈ Submodule.span ℂ S := Submodule.subset_span ⟨U.smul_mem _ hv, hi⟩
    simpa [ha] using (Submodule.span ℂ S).smul_mem a⁻¹ h
  obtain ⟨b, hb, he', hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  exact ⟨_, b, hi, he'.trans he, fun i => (hb i).2⟩

end ZilberPink.FixedSpan
