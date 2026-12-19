import ZilberPink.ACDUpper
import ZilberPink.ACDOpposed
import ZilberPink.ACDTensors
import ZilberPink.ACDGrowth

/-!
# Sufficient estimates on the nonnegative weight quotients

Integral coordinates above weight zero must decay. Coordinates
at and above weight zero must be bounded. On the full tensor
space only polynomial growth of the Weil diagonals is needed.
-/

namespace ZilberPink.Coordinates

open Set Filter Tensor NormedSpace WeightDescent
open scoped Topology Matrix.Norms.Frobenius

theorem WeightDescent.Integral.eq_zero_of_lt_one {I : Type} [Fintype I]
    {u : Space I} (hu : Integral u) (hn : ‖u‖ < 1) : u = 0 := by
  ext i
  obtain ⟨n,h⟩ := hu i
  have hb := (norm_le_pi_norm u i).trans_lt hn
  rw [← h,Complex.norm_intCast] at hb
  have he : |n| < 1 := by exact_mod_cast hb
  simp [← h,Int.abs_lt_one_iff.mp he]

namespace Variation.LogFrameAt

variable {X : Type} [TopologicalSpace X] {n r m k : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {l : Filter X} (D : V.LogFrameAt l)

/-- Limiting linear data in one tensor format.
The sign of the infinitesimal action corresponds to the inverse twist. -/
structure WeightData (m k : ℕ) where
  model : WeightDescent.Model (Word r m k)
  N : Mat r
  A : ℂ → Mat r
  analytic : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0
  untwist : ∀ᶠ x in l, D.F (D.t x) (D.L x) = exp (D.L x • N) * A (D.t x)
  derivative : ∀ u, HasDerivAt (fun z : ℂ => (rho m k (exp (z • (-N)))).mulVec u) (model.N u) 0
  kernel : ∀ j ≤ model.d, (negativeTest m k V.weight V.label (A 0)).toLinearMap.ker ≤ (model.P j).ker
  high : Space (Word r m k) →ₗ[ℂ] Space (Word r m k)
  integral : ∀ u, IntegralVec u → Integral (high u)
  weight : high.ker ≤ model.W
  height : Tendsto (fun x => (D.L x).im) l atTop

/-- The estimates concern integral tensors passing the Hodge test
with bounded self-pairing. The ordinary polynomial growth follows
from the Weil diagonal hypothesis by `tensor_growth`. -/
structure WeightModel (m k : ℕ) extends D.WeightData m k where
  growth : ∀ H : ℕ, ∃ (C : ℝ) (s : ℕ), ∀ᶠ x in l, ∀ u : Word r m k → ℂ,
    IntegralVec u → D.Passes x u → (pair m k D.Q u u).re ≤ (H : ℝ)^2 →
      ‖u‖ ≤ C * (1+‖D.L x‖)^s
  bounds : ∀ H : ℕ, ∃ C : ℝ, ∀ᶠ x in l, ∀ u : Word r m k → ℂ,
    IntegralVec u → D.Passes x u → (pair m k D.Q u u).re ≤ (H : ℝ)^2 →
      (D.L x).im * ‖high u‖^2 ≤ C ∧ ‖model.J 0 u‖ ≤ C

namespace WeightModel

variable {D} (B : D.WeightModel m k)

theorem finite_balanced (H : ℕ) :
    ∃ U : Finset (Word r m k → ℂ), ∀ᶠ x in l, ∀ u : Word r m k → ℂ,
      IntegralVec u → D.Passes x u → (pair m k D.Q u u).re ≤ (H:ℝ)^2 →
        u ∈ U ∧ B.model.N u = 0 ∧ B.model.P B.model.d u = 0 := by
  obtain ⟨C,hC⟩ := B.bounds H
  obtain ⟨C',s,hC'⟩ := B.growth H
  obtain ⟨U,hU⟩ := finite_weight_sector B.model s (max C C') B.analytic D.growth B.height B.derivative B.kernel
  refine ⟨U,?_⟩
  filter_upwards [hC,hC',hU,B.untwist,B.height.eventually (eventually_gt_atTop (max C 0))]
    with x hC hC' hU ht hx u hi hp hh
  obtain ⟨hb,hn⟩ := hC u hi hp hh
  have hzero : B.high u = 0 := by
    apply (B.integral u hi).eq_zero_of_lt_one
    by_contra! hz
    have he := mul_le_mul_of_nonneg_left (one_le_pow₀ hz (n := 2)) ((le_max_right C 0).trans hx.le)
    rw [mul_one] at he
    exact ((le_max_left C 0).trans_lt hx).not_ge (he.trans hb)
  refine hU u (B.weight hzero) hi (hn.trans (le_max_left _ _))
    ((hC' u hi hp hh).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) ?_
  rw [← ht,negativeTest_eq_zero]
  exact hp

include B in
theorem boundedWitness {i : X} {v : Word r m k → ℂ} (hv : IntegralVec v)
    (hf : ∃ᶠ x in l, x ∈ V.orbitLocus i v) : D.BoundedWitness i v := by
  obtain ⟨H,hH⟩ := exists_nat_ge (max 1 (pair m k (V.Q i) v v).re)
  have he : (pair m k (V.Q i) v v).re ≤ (H:ℝ)^2 := by
    have h₁ := (le_max_left _ _).trans hH
    have h₂ := (le_max_right _ _).trans hH
    nlinarith only [h₁,h₂]
  obtain ⟨U,hU⟩ := B.finite_balanced H
  obtain ⟨C,hC⟩ := (U.finite_toSet.image norm).bddAbove
  refine ⟨C,(hf.and_eventually ((D.eventually_mem_iff (i := i) hv).and hU)).mono ?_⟩
  rintro x ⟨hx,hm,hu⟩
  obtain ⟨u,hv',hp⟩ := hm.mp hx
  have h := hu u (integral_of_copy hv hv') hp (by rwa [pair_of_copy hv'])
  exact ⟨u,hv',hp,hC ⟨u,h.1,rfl⟩⟩

end WeightModel
end Variation.LogFrameAt
end ZilberPink.Coordinates
