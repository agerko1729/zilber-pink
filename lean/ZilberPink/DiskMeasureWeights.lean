import ZilberPink.DiskMeasureNormalize
import ZilberPink.DiskMeasureSymmetry
import ZilberPink.DiskMomentsLocal

/-!
# A probability measure and nonnegative polynomial weights
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

open MeasureTheory MeasureConstruction Filter Metric
open scoped Topology

variable {n : ℕ}

structure Distribution (n : ℕ) where
  μ : Measure (Vec n)
  probability : IsProbabilityMeasure μ
  conjugation : μ.map star = μ
  infinity : ℝ
  nonneg : 0 ≤ infinity
  integrable : Integrable (fun z => fs z/2) μ
  generic : ∀ p : ZPoly n, p ≠ 0 → ∀ᵐ z ∂μ, z ∈ principal p
  logs : ∀ p : ZPoly n, p ≠ 0 → Integrable (logNorm p) μ
  positive : ∀ p : ZPoly n, p ≠ 0 → 0 ≤ p.totalDegree*infinity + ∫ z, logNorm p z ∂μ

attribute [instance] Distribution.probability

namespace Distribution
variable (P : Distribution n)

def cost : ℝ := P.infinity + ∫ z, fs z/2 ∂P.μ

def weight (p : ZPoly n) : ℝ := p.totalDegree*P.infinity + ∫ z, logNorm p z ∂P.μ

theorem cost_nonneg : 0 ≤ P.cost :=
  add_nonneg P.nonneg (integral_nonneg fun z => div_nonneg (fs_nonneg z) (by norm_num))

theorem weight_nonneg {p : ZPoly n} (hp : p ≠ 0) : 0 ≤ P.weight p := P.positive p hp

theorem weight_C (a : ℤ) : P.weight (MvPolynomial.C a) = Real.log ‖(a:ℂ)‖ := by
  unfold weight logNorm DiskObstruction.cast
  rw [MvPolynomial.totalDegree_C]
  simp

theorem weight_mul {p q : ZPoly n} (hp : p ≠ 0) (hq : q ≠ 0) :
    P.weight (p*q) = P.weight p + P.weight q := by
  have he : logNorm (p*q) =ᵐ[P.μ] fun z => logNorm p z + logNorm q z := by
    filter_upwards [P.generic p hp,P.generic q hq] with z hz hz'
    simp only [logNorm,map_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hz')]
  unfold weight
  rw [MvPolynomial.totalDegree_mul_of_isDomain hp hq,Nat.cast_add,integral_congr_ae he,
    integral_add (P.logs p hp) (P.logs q hq)]
  ring

open Cardinal in
theorem ae_generic : ∀ᵐ z ∂P.μ, ∀ p : ZPoly n, p ≠ 0 → z ∈ principal p := by
  have : Countable (ZPoly n) := mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  exact ae_all_iff.mpr fun p => by
    by_cases h : p = 0
    · simp [h]
    exact (P.generic p h).mono fun _ he _ => he

end Distribution

theorem Positive.distribution {M ρ : ℝ} {U : Set (Vec n)} {C : Cutoff U} (h : Positive (sym C.f) M ρ) :
    ∃ P : Distribution n, P.cost = M ∧ (∫ z, C.f z ∂P.μ) = ρ := by
  obtain ⟨μ,hμ,hs,hi,h⟩ := exists_symmetric C.bound C.f.continuous h
  letI := hμ
  have he := h.at_infinity
  refine ⟨⟨μ,hμ,hs,_,sub_nonneg.mpr he.2,he.1,fun p hp => (h.polynomial hp).1,
    fun p hp => (h.polynomial hp).2.1,fun p hp => (h.polynomial hp).2.2⟩,sub_add_cancel _ _,hi⟩

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ K : ℝ} {x : ℕ → Vec n}

theorem exists_distribution (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x)
    (hk : g < κ) (hK : κ ≤ K) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ ∀ᶠ a in (L : Filter ℕ), ∀ k : ℝ, (u a:ℝ)^κ ≤ k → k ≤ (u a:ℝ)^K →
      ∀ q : ZPoly n, q ≠ 0 → ∃ (C : Cutoff (ball (x a) (Real.exp (-k*Real.log k)) ∩ principal q))
        (P : Distribution n), 0 < ∫ z, C.f z ∂P.μ ∧
          P.cost + (u a:ℝ)^ξ = 2*k^(1-ξ)*(∫ z, C.f z ∂P.μ) := by
  obtain ⟨ξ,hξ,hξ',h⟩ := exists_moments hu hm hi hk hK
  refine ⟨ξ,hξ,hξ',?_⟩
  filter_upwards [h] with a ha k hk₁ hk₂ q hq
  obtain ⟨C,M,ρ,h,h₁,h₂⟩ := ha k hk₁ hk₂ q hq
  obtain ⟨P,hP,he⟩ := h.distribution
  exact ⟨C,P,he.symm ▸ h₁,by rw [hP,he]; exact h₂⟩

end
end ZilberPink.Precision.DiskMoments
