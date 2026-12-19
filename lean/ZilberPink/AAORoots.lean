import Mathlib.Topology.Algebra.MvPolynomial
import ZilberPink.QPBox
import ZilberPink.PrimeChartLocus

/-!
# Two-sided bounds for nonzero roots of a specialized equation

If the nonzero coefficients remain separated at a point,
every nearby nonzero root stays away from zero.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial Filter
open scoped NNReal Topology

variable {M : ℝ} {p : Polynomial ℂ} {z : ℂ} {d : ℕ}

def InBounds (M : ℝ) (z : ℂ) : Prop := ‖z‖ ≤ M ∧ (z ≠ 0 → M⁻¹ ≤ ‖z‖)

theorem InBounds.root_le (hp : p ≠ 0) (hM : 0 < M) (h : ∀ i, InBounds M (p.coeff i))
    (hz : p.IsRoot z) : ‖z‖ ≤ M*M+1 := by
  let b : ℝ≥0 := ⟨M,hM.le⟩
  have hb : b⁻¹ ≤ ‖p.leadingCoeff‖₊ := by
    change M⁻¹ ≤ ‖p.leadingCoeff‖
    rw [← Polynomial.coeff_natDegree]
    exact (h _).2 (by simpa using (Polynomial.leadingCoeff_ne_zero.mpr hp))
  have hc : p.cauchyBound ≤ b*b+1 := by
    unfold Polynomial.cauchyBound
    rw [div_eq_mul_inv]
    apply add_le_add_left
    apply mul_le_mul' (Finset.sup_le fun i _ => (show ‖p.coeff i‖₊ ≤ b from (h i).1))
    simpa using inv_anti₀ (inv_pos.mpr (show 0 < b from hM)) hb
  exact (hz.norm_lt_cauchyBound hp).le.trans hc

theorem InBounds.root (hp : p ≠ 0) (hM : 0 < M) (h : ∀ i, InBounds M (p.coeff i))
    (hz : p.IsRoot z) : InBounds (M*M+1) z := by
  refine ⟨InBounds.root_le hp hM h hz,fun hn => ?_⟩
  have hr : p.reverse.IsRoot z⁻¹ := by
    letI := invertibleOfNonzero hn
    change p.reverse.eval₂ (RingHom.id _) z⁻¹ = 0
    rw [← invOf_eq_inv,Polynomial.eval₂_reverse_eq_zero_iff]
    exact hz
  have he := InBounds.root_le (mt Polynomial.reverse_eq_zero.mp hp) hM
    (fun i => by rw [Polynomial.coeff_reverse]; exact h _) hr
  rw [norm_inv] at he
  exact (inv_le_comm₀ (by positivity) (norm_pos_iff.mpr hn)).mpr he

/-- A separated specialization retains every nonzero coefficient. -/
def SeparatedCoeffs (f : Polynomial (MvPolynomial (Fin d) ℂ)) (M : ℝ) (x : Vec d) : Prop :=
  ∀ i, ‖eval x (f.coeff i)‖ ≤ M ∧ (f.coeff i ≠ 0 → M⁻¹ ≤ ‖eval x (f.coeff i)‖)

namespace SeparatedCoeffs

variable {f : Polynomial (MvPolynomial (Fin d) ℂ)} {x : Vec d}

theorem bounds (h : SeparatedCoeffs f M x) (hf : f ≠ 0) (hM : 0 < M)
    (he : (f.map (eval x)).IsRoot z) : InBounds (M*M+1) z := by
  have hp : f.map (eval x) ≠ 0 := by
    intro he
    have hn : eval x (f.coeff f.natDegree) ≠ 0 := norm_pos_iff.mp
      ((inv_pos.mpr hM).trans_le ((h _).2 (by simpa using Polynomial.leadingCoeff_ne_zero.mpr hf)))
    exact hn (by rw [← Polynomial.coeff_map,he,Polynomial.coeff_zero])
  apply InBounds.root hp hM _ he
  intro i
  rw [Polynomial.coeff_map]
  exact ⟨(h i).1,fun hn => (h i).2 (fun he => hn (by rw [he,map_zero]))⟩

theorem near (h : SeparatedCoeffs f M x) (hM : 0 < M) :
    ∀ᶠ y in 𝓝 x, SeparatedCoeffs f (M+1) y := by
  have hi (i : ℕ) (hi : i ∈ f.support) :
      ∀ᶠ y in 𝓝 x, ‖eval y (f.coeff i)‖ ≤ M+1 ∧ (M+1)⁻¹ ≤ ‖eval y (f.coeff i)‖ := by
    have hc := (f.coeff i).continuous_eval.norm.continuousAt (x := x)
    have hl := (h i).2 (Polynomial.mem_support_iff.mp hi)
    have he : (M+1)⁻¹ < M⁻¹ := (inv_lt_inv₀ (by linarith) hM).mpr (by linarith)
    filter_upwards [hc (gt_mem_nhds ((h i).1.trans_lt (lt_add_one M))),
      hc (lt_mem_nhds (he.trans_le hl))] with y h₁ h₂
    exact ⟨h₁.le,h₂.le⟩
  filter_upwards [(eventually_all_finset f.support).mpr hi] with y hy i
  by_cases hn : f.coeff i = 0
  · simp [hn,show 0 ≤ M+1 by linarith]
  obtain ⟨h₁,h₂⟩ := hy i (Polynomial.mem_support_iff.mpr hn)
  exact ⟨h₁,fun _ => h₂⟩

end SeparatedCoeffs
end ZilberPink.PrimeChart
