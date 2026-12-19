import ZilberPink.ACDWeight
import ZilberPink.ACDRescale

/-!
# A criterion independent of particular integral classes

A real isometric rescaling with polarizable limiting flag and
operator bounds on three parts of the tensor space yields all
weight estimates used by the one-variable finiteness theorem.
-/

namespace ZilberPink.Coordinates.Variation.LogFrameAt

open Filter Set Tensor WeightDescent
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r m k : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {l : Filter X} {D : V.LogFrameAt l} {T : X → Mat r}

theorem RescaledLimit.bound (h : D.RescaledLimit T) (m k H : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in l, ∀ u : Word r m k → ℂ, IntegralVec u → D.Passes x u →
      (pair m k D.Q u u).re ≤ (H:ℝ)^2 → ‖(rho m k (T x)).mulVec u‖ ≤ B := by
  obtain ⟨ε,hε,hl⟩ := h.lower m k
  refine ⟨1+(H:ℝ)^2/ε,by positivity,?_⟩
  filter_upwards [hl] with x hx u hi hp hh
  have hn := (le_div_iff₀ hε).mpr ((hx u hi.real hp).trans hh)
  nlinarith only [hn,sq_nonneg (‖(rho m k (T x)).mulVec u‖-1)]

namespace WeightData

variable (B : D.WeightData m k)

/-- Operator estimates for all complex vectors. The first concerns
the projection onto positive weights, the second nonnegative weights,
and the last the full tensor. -/
def RescalingBounds (T : X → Mat r) : Prop :=
  ∃ (C : ℝ) (s : ℕ), 0 ≤ C ∧ ∀ᶠ x in l, ∀ u : Word r m k → ℂ,
    let w := (rho m k (T x)).mulVec u
    (D.L x).im * ‖B.high u‖^2 ≤ C * ‖w‖^2 ∧
      ‖B.model.J 0 u‖ ≤ C * ‖w‖ ∧ ‖u‖ ≤ C * (1+‖D.L x‖)^s * ‖w‖

theorem exists_model_of_rescaled (hr : D.RescaledLimit T) (hb : B.RescalingBounds T) :
    ∃ A : D.WeightModel m k, A.toWeightData = B := by
  obtain ⟨C,s,hC,hb⟩ := hb
  refine ⟨⟨B,?_,?_⟩,rfl⟩
  · intro H
    obtain ⟨A,_,hA⟩ := hr.bound m k H
    refine ⟨C*A,s,?_⟩
    filter_upwards [hA,hb] with x ha hb u hi hp hh
    calc
      _ ≤ _ := (hb u).2.2
      _ ≤ C * (1+‖D.L x‖)^s * A := mul_le_mul_of_nonneg_left (ha u hi hp hh) (by positivity)
      _ = _ := by ring
  intro H
  obtain ⟨A,_,hA⟩ := hr.bound m k H
  refine ⟨max (C*A^2) (C*A),?_⟩
  filter_upwards [hA,hb] with x ha hb u hi hp hh
  have hu := ha u hi hp hh
  exact ⟨(hb u).1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) hC).trans
    (le_max_left _ _)),(hb u).2.1.trans ((mul_le_mul_of_nonneg_left hu hC).trans (le_max_right _ _))⟩

end WeightData
end ZilberPink.Coordinates.Variation.LogFrameAt
