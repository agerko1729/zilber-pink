import ZilberPink.ACXRational
import ZilberPink.ACXResidues
import Mathlib.Analysis.Matrix.Normed

/-!
# Algebraicity of horizontal maps on the punctured sphere

The Hom equation is allowed to be rectangular. Each entry
of the map is regular on the affine punctured line. The
coefficients of its numerator can be complex.
-/

namespace ZilberPink.Fuchsian

open Set Filter
open scoped Topology Matrix.Norms.Frobenius

variable {P : Finset ℂ}

theorem eventually_off (P : Finset ℂ) (p : ℂ) : ∀ᶠ z in 𝓝[≠] p, z ∉ P := by
  classical
  have ha : ∀ᶠ z in 𝓝 p, z ∉ P.erase p := (P.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz he h
  exact hz (Finset.mem_erase.mpr ⟨he,h⟩)

theorem off_large (P : Finset ℂ) : ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → z ∉ P := by
  obtain ⟨R,hR⟩ := (P.finite_toSet.image norm).bddAbove
  exact ⟨R+1,fun z hz hp => ((lt_add_one R).trans_le hz).not_ge (hR ⟨z,hp,rfl⟩)⟩

variable {r s : ℕ} {A : ℂ → Matrix (Fin r) (Fin r) ℂ} {B : ℂ → Matrix (Fin s) (Fin s) ℂ}
    {F : ℂ → Matrix (Fin s) (Fin r) ℂ}

def Horizontal (P : Finset ℂ) (A : ℂ → Matrix (Fin r) (Fin r) ℂ) (B : ℂ → Matrix (Fin s) (Fin s) ℂ)
    (F : ℂ → Matrix (Fin s) (Fin r) ℂ) : Prop :=
  ∀ z ∉ P, HasDerivAt F (B z * F z - F z * A z) z

def Regular (P : Finset ℂ) (F : ℂ → Matrix (Fin s) (Fin r) ℂ) : Prop :=
  ∃ N : ℕ, ∃ q : Matrix (Fin s) (Fin r) (Polynomial ℂ), ∀ z ∉ P, ∀ i j, F z i j = (q i j).eval z / poles P z ^ N

theorem Horizontal.analytic (h : Horizontal P A B F) (z : ℂ) (hz : z ∉ P) : AnalyticAt ℂ F z := by
  have hd : DifferentiableOn ℂ F (↑P : Set ℂ)ᶜ := fun y hy => (h y hy).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)

private theorem bound_derivative {z : ℂ} (h : HasDerivAt F (B z * F z - F z * A z) z)
    {x a b : ℝ} (hx : 0 ≤ x) (ha : x * ‖A z‖ ≤ a) (hb : x * ‖B z‖ ≤ b) :
    x * ‖deriv F z‖ ≤ (a+b) * ‖F z‖ := by
  have he : deriv F z = B z * F z - F z * A z := h.deriv
  rw [he]
  calc
    _ ≤ x * (‖B z‖ * ‖F z‖ + ‖F z‖ * ‖A z‖) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))) hx
    _ = (x * ‖A z‖ + x * ‖B z‖) * ‖F z‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add ha hb) (norm_nonneg _)

theorem Horizontal.logBoundAt (h : Horizontal P A B F) (ha : LogCoefficients P A) (hb : LogCoefficients P B)
    (p : ℂ) (hp : p ∈ P) : LogBoundAt F p := by
  obtain ⟨a,ha⟩ := ha.finite p hp
  obtain ⟨b,hb⟩ := hb.finite p hp
  refine ⟨a+b,?_⟩
  filter_upwards [eventually_off P p,ha,hb] with z hz ha' hb'
  exact ⟨(h z hz).differentiableAt,bound_derivative (h z hz) (norm_nonneg _) ha' hb'⟩

theorem Horizontal.logBoundInfinity (h : Horizontal P A B F) (ha : LogCoefficients P A)
    (hb : LogCoefficients P B) : LogBoundInfinity F := by
  obtain ⟨a,R,hR⟩ := ha.infinite
  obtain ⟨b,S,hS⟩ := hb.infinite
  obtain ⟨T,hT⟩ := off_large P
  refine ⟨a+b,max T (max R S),fun z hz => ?_⟩
  obtain ⟨ht,hs⟩ := max_le_iff.mp hz
  obtain ⟨hr,hs⟩ := max_le_iff.mp hs
  have hd := h z (hT z ht)
  exact ⟨hd.differentiableAt,bound_derivative hd (norm_nonneg _) (hR z hr) (hS z hs)⟩

theorem regular_of_power_bounds (ha : ∀ z ∉ P, AnalyticAt ℂ F z)
    (hl : ∀ z ∈ P, PowerBoundAt F z) (hi : PowerBoundInfinity F) : Regular P F := by
  obtain ⟨N,h⟩ := rational_of_power_bounds ha hl hi
  let L (i : Fin s) (j : Fin r) : Matrix (Fin s) (Fin r) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun T => T i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  choose q hq using (fun i j => h (L i j).toContinuousLinearMap)
  exact ⟨N,q,fun z hz i j => hq i j z hz⟩

theorem Horizontal.regular (h : Horizontal P A B F) (ha : LogCoefficients P A) (hb : LogCoefficients P B) :
    Regular P F :=
  regular_of_power_bounds h.analytic (fun p hp => (h.logBoundAt ha hb p hp).power_bound)
    (h.logBoundInfinity ha hb).power_bound

theorem regular_of_residues (h : Horizontal P (residues P A) (residues P B) F) : Regular P F :=
  h.regular (logCoefficients_residues P A) (logCoefficients_residues P B)

end ZilberPink.Fuchsian
