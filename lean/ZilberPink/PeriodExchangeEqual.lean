import ZilberPink.PeriodExchangeJoint
import ZilberPink.ExactBoundaryClasses

/-!
# Algebraicity of the locus where the two pullback periods coincide
-/

namespace ZilberPink.Coordinates.PeriodSymmetry

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Variation HodgeSum
variable {T X : Type} [TopologicalSpace T] [TopologicalSpace X] [IrreducibleSpace X]
    {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {V : Variation M r}
    {z : X} {Γ : Subgroup (RationalChange r)} {hΓ : V.monodromyGroup z ≤ Γ}

variable {f g : T → X} (hf : N.RegularInCharts M f) (hg : N.RegularInCharts M g)

variable [IrreducibleSpace T] (hs : N.Smooth) (hc : N.HasExactCrossingCover)
include hf hg hs hc

theorem Marked.isClosed_equal (h : Marked V hΓ) :
    IsClosed {t | V.chosenPeriodMap hΓ (f t) = V.chosenPeriodMap hΓ (g t)} := by
  let W := joint hf hg V
  have hQ : ∀ i, W.Q i = block (V.Q z) (V.Q z) := by
    intro i
    change block (V.Q (f i)) (V.Q (g i)) = _
    rw [h.constant (f i),h.constant (g i)]
  have hd := (V.polarized z z (V.covers z)).nondegenerate
  rw [h.locus_eq hf hg]
  refine isClosed_locus W _ hQ ((W.tensorVariation 2 1).boundedComponents_of_exact hs hc rfl)
    (by rw [block_det];exact mul_ne_zero hd hd) (h.joint_stable hf hg) ?_
  rintro _ ⟨e,he,rfl⟩
  exact ⟨exchange_isometry _ (h.isometry he),exchange_integral _ (h.integral _ he)⟩

theorem isClosed_equal (V : Variation M r) (ht : M.Smooth)
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel ht z Γ) :
    IsClosed {t | V.chosenPeriodMap hΓ (f t) = V.chosenPeriodMap hΓ (g t)} := by
  obtain ⟨P⟩ := V.exists_integralPresentation ht hΓ hl
  simp only [same_presentation P hΓ]
  exact (marked_presentation P hΓ).isClosed_equal hf hg hs hc
end
end ZilberPink.Coordinates.PeriodSymmetry
