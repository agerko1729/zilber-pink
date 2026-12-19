import ZilberPink.ACMSections

/-!
# The source computation for graded packets

On a product the cost is bounded by the normalized entropy
loss of its kernel factor up to fixed multiples and
vanishing errors. A square root estimate compares costs
in each section. Only the literal reading is used for
the arrow from the full summand.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

namespace Packet

open Readings Filter
open scoped Topology

variable {q : ℕ} (I : Ultrafilter ℕ) (F : ℕ → Frame q) (J : ℕ → Finset (Fin q))
    (s h b : ℕ → ℕ) (t : ℕ) (Δ : Subgroups q)

structure Source (left : Cost q) where
  copies : ℕ → ℕ
  positive : ∀ᶠ i in (I : Filter ℕ), 0 < copies i
  unread : Unread I J s h copies t
  cost : Sections F J h copies Δ → Reading J h copies → ℕ → ℝ
  grade : ∀ σ x d, HasProduct I F J h copies Δ σ x d →
    Controlled I (cost σ x) (fun i => kernelLoss F J h copies Δ d i / scale q s copies i)
  compare : ∀ x σ, ∃ (C : ℝ) (e : ℕ → ℝ), Vanishes I e ∧ ∀ᶠ i in (I : Filter ℕ),
    ‖cost σ unread.read i - cost σ x i‖ ≤ C * Real.sqrt (entropyGap (scale q s copies) unread.read x i) + e i
  include_cost : ∀ σ, Controlled I (left (fun i => thick ((F i).space (J i)) (h i))) (cost σ unread.read)

variable {I F J s h t Δ} {left : Cost q}

theorem Source.of_split (H : Source I F J s h t Δ left)
    (x : Reading J h H.copies) (hx : Split I F J h H.copies Δ x) :
    ∃ σ, Vanishes I (H.cost σ x) := by
  obtain ⟨σ,hσ⟩ := sections_of_split hx
  refine ⟨σ,(H.grade σ x (fun _ => id) hσ).vanishes ?_⟩
  simp only [kernelLoss_id,zero_div]
  exact tendsto_const_nhds

def Source.reading (H : Source I F J s h t Δ left) (hs : Tendsto s (I : Filter ℕ) atTop) :
    ReadingTest I F J s h t Δ (fun X => Vanishes I (left X)) :=
  ReadingTest.of_entropy H.unread (scale q s H.copies) (scale_positive hs H.positive)
    (copies_normalized hs H.positive) H.cost H.of_split H.compare fun σ => (H.include_cost σ).vanishes

end Packet

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
