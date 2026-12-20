import ZilberPink.SpinFieldFrame
import ZilberPink.SpinFieldCritical
import ZilberPink.SpinFieldEigen
import ZilberPink.SpinPointRotation

/-!
# Arithmeticity of a parameter with zero Hodge orbit rank
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3} {C : Realization V A}

open Infinitesimal
variable {i : Space P} {j : Fin 3}

theorem Good.algebraic (h : Good C j) (h₀ : V.pointOrbitRank i = 0) :
    IsAlgebraic ℚ (coord i) := by
  by_contra hn
  have hi := active_transcendental h.arithmetic h.adapted h.weight h.shape h.index h.moving hn
  have hm := hi.self_of_nhds
  let v := ray C j i
  let x := coord i
  have hb : Polarized 0 V.label (V.Q i) (V.H i i) := by
    simpa only [h.weight] using V.polarized i i (V.covers i)
  have hr : Filtered.rank (parabolicSpace V.label (V.H i i))
      (lieSpace (rational_pointGroup 0 V.label (V.H i i) hb.basis)) = 0 := by
    simpa only [Variation.pointOrbitRank,Variation.pointLieSpace,h.weight] using h₀
  have hv : v x ∈ piece V.label (V.H i i) 1 := by simpa only [line_coord] using hm.ray.highest
  have hv' : v x ≠ 0 := hm.ray.nonzero
  apply hn
  apply ArithmeticDerivation.detects
  intro δ
  obtain ⟨G,hG,hg⟩ := exists_canonical h.weight h.moving h.regular hi δ
  obtain ⟨u,hu⟩ := h.tangent hi hG hg
  let D := discrepancy δ (C.C i) G x
  change δ x • deriv v x = δ ∘ v x + D.mulVec (v x) + u • v x at hu
  obtain ⟨U,hU,L,hL,hf⟩ := marked_neutral hi hG
  obtain ⟨R,hR,hR',c,hc,he⟩ := exists_point_rotation hb h.shape hr hv' hv hL
  have hx : x ∈ U := mem_of_mem_nhds hU
  obtain ⟨a,ha⟩ := hf R hR hR' x hx x hx ⟨c,hc⟩
  obtain ⟨s,hs⟩ := he _ (derivative_eigen δ hv' hc)
  obtain ⟨t,ht⟩ := he _ (neutral_eigen (B:=D) ha hc)
  rw [hs,ht,←add_smul,←add_smul] at hu
  by_contra he'
  have hk : deriv v x = ((δ x)⁻¹ * (s+t+u)) • v x := by
    rw [←smul_smul,←hu,inv_smul_smul₀ (show δ x ≠ 0 from he')]
  exact hm.ray.moving _ hk

end
end ZilberPink.Fuchsian.SpinSquare.PointField
