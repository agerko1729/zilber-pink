import ZilberPink.ThermalSpectrum
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory
variable {I Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- All tensor prices and scores are divided by the tensor power. The
probability space samples an infinite place and then its local functional.
Finite places enter only through an aggregate and an upper budget. -/
structure Sectors (I : Type*) where
  logD : ℝ
  logQ : ℝ
  flags : ℝ
  tau : ℝ
  logD_pos : 0 ≤ logD
  logQ_pos : 0 ≤ logQ
  flags_pos : 0 ≤ flags
  tau_pos : 0 < tau
  spectrum : Spectrum I
  score : I → ℝ
  arch : ℝ → I → Ω → ℝ
  finitePrice : ℝ → I → ℝ
  displaced : ℝ → ℝ → I → ℝ
  logF : I → Ω → ℝ
  b : Ω → ℝ
  finBudget : ℝ
  b_pos : ∀ x, 0 ≤ b x
  fin_pos : 0 ≤ finBudget
  scored : ℝ → Ω → ℝ
  int_b : Integrable b μ
  int_arch : ∀ h, 0 < h → ∀ i, Integrable (arch h i) μ
  int_scored : ∀ h, 0 < h → Integrable (scored h) μ
  frobenius : ∀ i x, logF i x ≤ (logD+logQ)/2 + b x
  norm_arch : ∀ h, 0 < h → ∀ i x, arch h i x ≤
    spectrum.gamma h i - score i + h*(logD+logQ) + tau*logF i x
  norm_finite : ∀ h, 0 < h → ∀ i, finitePrice h i ≤
    spectrum.gamma h i - score i + h*(logD+logQ) + tau*finBudget
  project : ∀ h, 0 < h → ∀ i x, arch h i x + score i ≤ scored h x
  soft : ∀ h, 0 < h → ∀ x, ∃ a : ℝ, ∀ p : ℕ, 0 < p → ∃ i,
    scored h x ≤ arch h i x + score i + a*Real.log (p+1)/(p:ℝ)
  translate : ∀ h, 0 < h → ∀ g, 0 < g → ∀ i,
    spectrum.gamma (h+2*g) i - score i + (h+2*g)*(logD+logQ) ≤ displaced h g i + g*flags

namespace Sectors
variable {μ} (S : Sectors μ I)

def budget := (∫ x, S.b x ∂μ) + S.finBudget

def geometric (h : ℝ) (i : I) := S.spectrum.gamma h i - S.score i + h*(S.logD+S.logQ)

def margin (h g : ℝ) (i : I) := S.geometric h i + 2*g*S.logD - S.displaced h g i

def normalized (h : ℝ) (x : Ω) := S.scored h x - (h+S.tau/2)*(S.logD+S.logQ)

def deficit (h : ℝ) (i : I) (x : Ω) :=
  S.geometric h i + S.tau*((S.logD+S.logQ)/2 + S.b x) - S.arch h i x

/-- The aggregate bridge inequality after normalization by the tensor power. -/
def Bridge : Prop := ∀ h, 0 < h → ∀ g, 0 < g → ∀ i,
  S.tau/2*S.logD - 2*S.margin h g i - Real.log 2/(2*g)*S.tau^2*S.logD ≤
    (∫ x, S.arch h i x ∂μ) + S.finitePrice h i - 2*S.geometric h i

def errorBound (g : ℝ) := 2*S.tau*S.budget + S.tau/2*S.logQ +
  2*g*S.flags + Real.log 2/(2*g)*S.tau^2*S.logD

theorem budget_pos : 0 ≤ S.budget := add_nonneg (integral_nonneg S.b_pos) S.fin_pos

theorem errorBound_pos {g : ℝ} (hg : 0 < g) : 0 ≤ S.errorBound g := by
  have h₁ := S.tau_pos
  have h₂ := S.logD_pos
  have h₃ := S.logQ_pos
  have h₄ := S.flags_pos
  have h₅ := S.budget_pos
  unfold errorBound
  positivity

theorem deficit_nonneg {h : ℝ} (hh : 0 < h) (i : I) (x : Ω) : 0 ≤ S.deficit h i x := by
  unfold deficit geometric
  linarith only [S.norm_arch h hh i x,mul_le_mul_of_nonneg_left (S.frobenius i x) S.tau_pos.le]

theorem scored_upper {h : ℝ} (hh : 0 < h) (x : Ω) :
    S.normalized h x ≤ S.spectrum.height h + S.tau*S.b x := by
  obtain ⟨b,hb⟩ := S.soft h hh x
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨p,hp,he'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((log_sector_cost b).eventually (gt_mem_nhds he))).exists
  obtain ⟨i,hi⟩ := hb p hp
  have hv := S.deficit_nonneg hh i x
  unfold deficit geometric at hv
  unfold normalized
  linarith only [hv,hi,he',S.spectrum.le_height hh i]

theorem projections {h : ℝ} (hh : 0 < h) (i : I) (x : Ω) :
    0 ≤ S.spectrum.height h + S.tau*S.b x - S.normalized h x ∧
    S.spectrum.height h + S.tau*S.b x - S.normalized h x ≤
      S.spectrum.height h - S.spectrum.gamma h i + S.deficit h i x := by
  refine ⟨sub_nonneg.mpr (S.scored_upper hh x),?_⟩
  unfold normalized deficit geometric
  linarith only [S.project h hh i x]

theorem margin_bound {h g : ℝ} (hh : 0 < h) (hg : 0 < g) (i : I) :
    S.margin h g i ≤ S.spectrum.gamma h i - S.spectrum.gamma (h+2*g) i - 2*g*S.logQ + g*S.flags := by
  unfold margin geometric
  linarith only [S.translate h hh g hg i]

end Sectors
end
end ZilberPink.Thermal
