import ZilberPink.ThermalLocal
import ZilberPink.ThermalVolume

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory

namespace Matrices

variable {q d l : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Geometric and finite prices of the unscored sectors are recorded
per copy. At infinite places the sample uses actual matrices obtained
by applying a field automorphism to the entries before scoring. -/
structure Prices (μ : Measure Ω) (T : Mat q d l) where
  pivots : Pivots T
  emb : Ω → ℂ ≃+* ℂ
  s : Fin l → ℝ
  low : ℝ
  score_low : ∀ i, low ≤ s (pivots.label i)
  tau : ℝ
  tau_pos : 0 < tau
  flags : ℝ
  flags_pos : 0 ≤ flags
  H : ℝ → Slice T → ℝ
  W : ℝ → ℝ → Slice T → ℝ
  hub : ∀ {a b}, 0 < a → a ≤ b → ∀ i, H b i ≤ H a i + (b-a)*(Real.log d+Real.log q)
  upper : ∀ a, 0 < a → ∃ c, ∀ i, H a i + i.meanScore s ≤ c
  pivot : ∀ a, 0 < a → ∀ p (hp : 0 < p) (v : Word p q),
    a*(Real.log d + Real.log (multiplicity (count v))/p) ≤ H a (pivots.slice hp v)
  translate : ∀ h, 0 < h → ∀ g, 0 < g → ∀ i, H (h+2*g) i ≤ W h g i + g*flags
  b : Ω → ℝ
  finBudget : ℝ
  int_b : Integrable b μ
  b_pos : ∀ z, 0 ≤ b z
  fin_pos : 0 ≤ finBudget
  operator : ∀ z v, ∑ i, ‖(T.map (emb z)).mulVec v i‖^2 ≤ (Real.exp (b z))^2 * ∑ j, ‖v j‖^2
  arch : ℝ → Ω → LocalPrice q d l tau
  fin : ℝ → Slice T → ℝ
  int_arch : ∀ h, 0 < h → ∀ i : Slice T,
    Integrable (fun z => (arch h z).value i.p (sector (T.map (emb z)) i.x)) μ
  int_scored : ∀ h, 0 < h → Integrable (fun z => (arch h z).scoredValue (T.map (emb z)) s) μ
  arch_bound : ∀ h, 0 < h → ∀ (i : Slice T) z,
    (arch h z).value i.p (sector (T.map (emb z)) i.x) ≤
      i.p * H h i + tau * Real.log (frobenius (sector (T.map (emb z)) i.x))
  fin_bound : ∀ h, 0 < h → ∀ i, fin h i ≤ H h i + tau*finBudget

namespace Prices

variable {T : Mat q d l} (P : Prices μ T)

def spectrum : Spectrum (Slice T) where
  gamma a i := P.H a i + i.meanScore P.s - a*(Real.log d+Real.log q)
  hub := by
    intro a b ha hab i
    linarith only [P.hub ha hab i]
  upper := by
    intro a ha
    obtain ⟨c,hc⟩ := P.upper a ha
    exact ⟨c - a*(Real.log d+Real.log q),by rintro _ ⟨i,rfl⟩;exact sub_le_sub_right (hc i) _⟩
  floor := P.low
  lower := P.pivots.floor P.score_low P.pivot

def sectors : Sectors μ (Slice T) where
  logD := Real.log d
  logQ := Real.log q
  flags := P.flags
  tau := P.tau
  logD_pos := Real.log_nonneg (by exact_mod_cast P.pivots.dim)
  logQ_pos := Real.log_nonneg (by exact_mod_cast P.pivots.row)
  flags_pos := P.flags_pos
  tau_pos := P.tau_pos
  spectrum := P.spectrum
  score i := i.meanScore P.s
  arch h i z := (P.arch h z).value i.p (sector (T.map (P.emb z)) i.x)/i.p
  finitePrice := P.fin
  displaced := P.W
  logF i z := Real.log (frobenius (sector (T.map (P.emb z)) i.x))/i.p
  b := P.b
  finBudget := P.finBudget
  b_pos := P.b_pos
  fin_pos := P.fin_pos
  scored h z := (P.arch h z).scoredValue (T.map (P.emb z)) P.s
  int_b := P.int_b
  int_arch h hh i := (P.int_arch h hh i).div_const _
  int_scored := P.int_scored
  frobenius i z := by
    rw [div_le_iff₀ i.real_pos,mul_comm]
    exact sector_logF P.pivots.row P.pivots.dim (P.operator z) i.x ((sector_map_ne _ _ _).mpr i.ne)
  norm_arch h hh i z := by
    simp only [spectrum]
    have hp := i.real_pos
    field_simp
    linarith only [P.arch_bound h hh i z]
  norm_finite h hh i := by
    simp only [spectrum]
    linarith only [P.fin_bound h hh i]
  project h _ i z := (P.arch h z).projected P.s i.x i.pos ((sector_map_ne _ _ _).mpr i.ne)
  soft h _ z := by
    refine ⟨(P.arch h z).width * l,fun p hp => ?_⟩
    let i := P.pivots.slice hp (fun _ => ⟨0,P.pivots.row⟩)
    have hi : ∃ x : Counts p l, sector (T.map (P.emb z)) x ≠ 0 :=
      ⟨i.x,(sector_map_ne _ _ _).mpr i.ne⟩
    obtain ⟨x,hn,hx⟩ := (P.arch h z).soft_bound P.s hp hi
    exact ⟨⟨p,hp,x,(sector_map_ne _ _ _).mp hn⟩,hx⟩
  translate h hh g hg i := by
    simp only [spectrum]
    linarith only [P.translate h hh g hg i]

theorem geometric_eq (h : ℝ) (i : Slice T) : P.sectors.geometric h i = P.H h i := by
  simp only [Sectors.geometric,sectors,spectrum]
  ring

end Prices
end Matrices
end
end ZilberPink.Thermal
