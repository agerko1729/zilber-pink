import ZilberPink.RiemannMomentArray
import ZilberPink.ArithmeticAutomorphism

/-!
# Transport of coefficient arrays by complex field automorphisms
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

variable {a : Param n m} {t : ℂ} {v : Rows d n ℂ} (σ : ℂ ≃+* ℂ)

theorem Presents.transform (h : Presents a t v) :
    Presents (σ ∘ a) (σ t) (convertRows σ v) := by
  obtain ⟨⟨k,hk⟩,hv⟩ := h
  refine ⟨⟨k,σ.injective.comp hk⟩,fun b w => ?_⟩
  obtain ⟨z,rfl⟩ := σ.surjective w
  exact (map_value σ.toRingHom a b t z).symm.trans
    ((congrArg σ (hv b z)).trans (map_form σ.toRingHom v b z))

theorem good_transform {P Q : Finset ℂ} (hσ : ∀ z, z ∈ P ↔ σ z ∈ Q) (h : a ∈ Good d P) :
    σ ∘ a ∈ Good d Q := by
  intro u hu
  obtain ⟨z,rfl⟩ := σ.surjective u
  obtain ⟨w,hw⟩ := h z (mt (hσ z).mp hu)
  exact ⟨_,hw.transform σ⟩

theorem algebraic_preserves {P : Finset ℂ} (h : ∀ z ∈ P, IsAlgebraic ℚ z)
    (s : ArithmeticAut) (z : ℂ) : z ∈ P ↔ s z ∈ P := by
  refine ⟨fun hz => by rwa [s.fix (h _ hz)],fun hz => ?_⟩
  have he : s z = z := s.injective (s.fix (h _ hz))
  rwa [he] at hz

end Moments

end
end ZilberPink.RiemannCover
