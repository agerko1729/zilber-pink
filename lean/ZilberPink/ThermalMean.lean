import ZilberPink.ThermalPrices

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory

namespace Matrices.Prices
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q d l : ℕ} {T : Mat q d l} (P : Prices μ T)

/-- The physical dimension of the legs on either side of a sector
of power p is d^p. Box prices here are per sector, before division by p. -/
def MeasuredBoxes : Prop :=
  ∀ h, 0 < h → ∀ g, 0 < g → ∀ i : Slice T, Nonempty
    (Boxes g P.tau (Real.log ((d:ℝ)^i.p))
      ((∫ z, (P.arch h z).value i.p (sector (T.map (P.emb z)) i.x) ∂μ) + i.p*P.fin h i)
      (i.p*P.W h g i))

theorem bridge (hb : P.MeasuredBoxes) : P.sectors.Bridge := by
  intro h hh g hg i
  obtain ⟨B⟩ := hb h hh g hg i
  have hlog : 0 ≤ Real.log ((d:ℝ)^i.p) := by
    rw [Real.log_pow]
    exact mul_nonneg i.real_pos.le (Real.log_nonneg (by exact_mod_cast P.pivots.dim))
  have ht := B.bridge hg hlog (i.p*P.H h i)
  rw [Real.log_pow] at ht
  rw [Sectors.margin,P.geometric_eq]
  dsimp only [sectors]
  rw [integral_div]
  have hp := i.real_pos
  field_simp at ht ⊢
  linarith only [ht]

/-- Local hub transport and the identity-wire lower bound. -/
structure HubBounds : Prop where
  hub : ∀ {a b}, 0 < a → a ≤ b → ∀ z, P.sectors.scored b z ≤ P.sectors.scored a z + (b-a)*(Real.log d+Real.log q)
  pivot : ∀ z a, 0 < a → ∀ p (hp : 0 < p) (v : Word p q),
    a*(Real.log d + Real.log (multiplicity (count v))/p) ≤ P.sectors.arch a (P.pivots.slice hp v) z

theorem volume_limit (hh : P.HubBounds) :
    ∃ vol : Ω → ℝ, ∀ z, Tendsto (fun h => P.sectors.normalized h z) atTop (𝓝 (vol z)) := by
  apply exists_volume
  · intro a b ha hab z
    change P.sectors.scored b z - (b+P.tau/2)*(Real.log d+Real.log q) ≤
      P.sectors.scored a z - (a+P.tau/2)*(Real.log d+Real.log q)
    linarith only [hh.hub ha hab z]
  intro z
  refine ⟨P.low - P.tau/2*(Real.log d+Real.log q),fun a ha => ?_⟩
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨i,hi⟩ := P.pivots.floor (H := fun a i => P.sectors.arch a i z) P.score_low (hh.pivot z) a ha ε he
  have hp : P.sectors.arch a i z + i.meanScore P.s ≤ P.sectors.scored a z := P.sectors.project a ha i z
  change _ ≤ P.sectors.scored a z - (a+P.tau/2)*(Real.log d+Real.log q) + ε
  linarith only [hi,hp]

/-- The bound is uniform in the displacement. The geometric target
depends on the matrix, scores and placement, independently of the sampled place. -/
theorem mean_absolute [IsProbabilityMeasure μ] (hb : P.MeasuredBoxes) (hh : P.HubBounds) :
    ∃ vol : Ω → ℝ, (∀ z, Tendsto (fun h => P.sectors.normalized h z) atTop (𝓝 (vol z))) ∧
    Integrable (fun z => |vol z - P.spectrum.center|) μ ∧
    ∀ g : ℝ, 0 < g → (∫ z, |vol z - P.spectrum.center| ∂μ) ≤
      2*P.tau*((∫ z, P.b z ∂μ) + P.finBudget) + P.tau/2*Real.log q +
      2*g*P.flags + Real.log 2/(2*g)*P.tau^2*Real.log d := by
  obtain ⟨vol,hv⟩ := P.volume_limit hh
  have he := P.bridge hb
  exact ⟨vol,hv,(P.sectors.mean_error he hv zero_lt_one).1,fun _ hg => (P.sectors.mean_error he hv hg).2⟩

end Matrices.Prices
end
end ZilberPink.Thermal
