import ZilberPink.Detector
import ZilberPink.PointGroupDegree

/-!
# Bounded tensor detection for pure Hodge data

The format of the tensor representation can be bounded before
choosing the splitting frame. The integral generator of its
detecting line can still have arbitrarily large entries.
-/

namespace ZilberPink.Coordinates.Tensor

variable {r d : ℕ} {G : Set (Mat r)}

/-- A degree bound for equations gives the same bound for the
first tensor exponent. -/
theorem lineDetector_of_boundedEquations (hG : RationalGroup G) (hd : BoundedEquations G d) :
    ∃ D : LineDetector G, D.m = d ∧ D.k ≤ Fintype.card (Slot r d × Slot r d) := by
  apply exists_lineDetector_of_degree hG d
  intro T
  refine ⟨fun ht => ⟨hG.det_ne ht, fun _ hx => invariant d G hG ht hx⟩, ?_⟩
  rintro ⟨ht, h⟩
  have hT : act d T ∈ hull d G := by
    simpa only [act_one, mul_one] using h _ (act_mem d G hG.one_mem)
  obtain ⟨F, hf, he⟩ := hd
  rw [he]
  refine ⟨ht, fun f hmem => ?_⟩
  obtain ⟨L, hL⟩ := linear_eval_of_degree f d (hf f hmem)
  have hk : hull d G ≤ L.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨S, hs, rfl⟩
    change L (act d S) = 0
    rw [hL]
    exact (he ▸ hs).2 f hmem
  rw [← hL]
  exact hk hT

/-- For fixed rank and bounded indices, every invertible splitting
frame has an integral detecting line in one of finitely many tensor
representations. No polarization hypothesis is needed. -/
theorem uniform_pointGroup_detector (r b : ℕ) :
    ∃ m k : ℕ, ∀ (w : ℤ) (a : Fin r → ℤ), MatrixWords.characterDegree w a ≤ b →
      ∀ B : Mat r, B.det ≠ 0 → ∃ D : LineDetector (pointGroup w a B), D.m = m ∧ D.k ≤ k := by
  obtain ⟨d, hd⟩ := pointGroup_boundedEquations r b
  exact ⟨d, Fintype.card (Slot r d × Slot r d), fun w a ha B hB =>
    lineDetector_of_boundedEquations (rational_pointGroup w a B hB) (hd w a ha B hB)⟩

end ZilberPink.Coordinates.Tensor
