import ZilberPink.YFBounded
import ZilberPink.MLTraceField
import ZilberPink.RepresentationTrace

/-!
# Distinguishing monodromy matrices by a bounded list of short tests
-/

namespace ZilberPink.Energy

open Set Arithmetic

variable {F : Type*} [Group F] {r : ℕ} {S : Set F}
    (ρ : F →* Matrix (Fin r) (Fin r) ℂ)

theorem tests_span (hg : Submonoid.closure S = ⊤) :
    Submodule.span ℂ (ρ '' tests S (r ^ 2)) = Submodule.span ℂ (range ρ) := by
  refine le_antisymm (Submodule.span_mono (image_subset_range ..)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨a, rfl⟩
  have h := mem_wordSpan_finrank ℂ ρ S hg a
  have hd : Module.finrank ℂ (Matrix (Fin r) (Fin r) ℂ) = r ^ 2 := by simp [Module.finrank_matrix, pow_two]
  rw [hd] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨w, hw, hl, rfl⟩
  exact ⟨_, ⟨w, hw, hl, rfl⟩, rfl⟩

theorem separating_tests (hg : Submonoid.closure S = ⊤) (hs : TraceSeparates ρ) :
    ∃ (d : ℕ) (u : Fin d → F), d ≤ r ^ 2 ∧ (∀ i, u i ∈ tests S (r ^ 2)) ∧
      InjOn (fun A i => (A * ρ (u i)).trace) (range ρ) := by
  have h := Submodule.exists_fun_fin_finrank_span_eq ℂ (ρ '' tests S (r ^ 2))
  rw [tests_span ρ hg] at h
  obtain ⟨b, hb, he, _⟩ := h
  choose u hu heq using hb
  refine ⟨_, u, ?_, hu, ?_⟩
  · exact (Submodule.finrank_le _).trans_eq (by simp [Module.finrank_matrix, pow_two])
  intro A hA B hB hf
  apply sub_eq_zero.mp
  apply hs _ (Submodule.sub_mem _ (Submodule.subset_span hA) (Submodule.subset_span hB))
  intro a
  have hm : ρ a ∈ Submodule.span ℂ (range b) := by rw [he]; exact Submodule.subset_span (mem_range_self a)
  suffices ∀ x ∈ Submodule.span ℂ (range b), ((A - B) * x).trace = 0 from this _ hm
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    rw [← heq, sub_mul, Matrix.trace_sub]
    exact sub_eq_zero.mpr (congrFun hf i)
  | zero => simp
  | add x y _ _ ha hb => rw [mul_add, Matrix.trace_add, ha, hb, add_zero]
  | smul c x _ hx => rw [mul_smul_comm, Matrix.trace_smul, hx, smul_zero]

end ZilberPink.Energy
