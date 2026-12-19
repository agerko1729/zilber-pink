import ZilberPink.ArcResolutionDone
import ZilberPink.PeriodExchangeSquare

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

variable [IrreducibleSpace T] (hs : N.Smooth)
include hf hg hs

theorem Marked.isClosed_coincident (h : Marked V hΓ) :
    IsClosed {t | V.chosenPeriodMap hΓ (f t) = V.chosenPeriodMap hΓ (g t)} := by
  let W := joint hf hg V
  have hQ : ∀ i, W.Q i = block (V.Q z) (V.Q z) := by
    intro i
    change block (V.Q (f i)) (V.Q (g i)) = _
    rw [h.constant (f i),h.constant (g i)]
  have hd := (V.polarized z z (V.covers z)).nondegenerate
  rw [h.locus_eq hf hg]
  refine isClosed_locus W _ hQ ((W.tensorVariation 2 1).hasBoundedComponents hs rfl)
    (by rw [block_det];exact mul_ne_zero hd hd) (h.joint_stable hf hg) ?_
  rintro _ ⟨e,he,rfl⟩
  exact ⟨exchange_isometry _ (h.isometry he),exchange_integral _ (h.integral _ he)⟩

theorem isClosed_coincident (V : Variation M r) (ht : M.Smooth)
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel ht z Γ) :
    IsClosed {t | V.chosenPeriodMap hΓ (f t) = V.chosenPeriodMap hΓ (g t)} := by
  obtain ⟨P⟩ := V.exists_integralPresentation ht hΓ hl
  simp only [same_presentation P hΓ]
  exact (marked_presentation P hΓ).isClosed_coincident hf hg hs
end
end ZilberPink.Coordinates.PeriodSymmetry

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) {z : X} {Γ : Subgroup (RationalChange r)}

theorem Variation.isClosed_period_relation (hs : M.Smooth)
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) :
    IsClosed {t : M.Product M | V.chosenPeriodMap hΓ t.fst = V.chosenPeriodMap hΓ t.snd} :=
  PeriodSymmetry.isClosed_coincident (M.regular_fst M) (M.regular_snd M)
    (M.smooth_segre M hs hs) V hs hΓ hl

end
end ZilberPink.Coordinates
