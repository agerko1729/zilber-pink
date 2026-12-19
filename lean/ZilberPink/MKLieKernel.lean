import Mathlib.Analysis.Calculus.Deriv.Prod
import ZilberPink.PeriodDomain
import ZilberPink.FlagOrbitDerivative
import ZilberPink.ARRegularHom

/-!
# Period tangents in the kernel of a representation

When a regular homomorphism takes the moving Weil operator
to a constant, the real arcs representing twice the flag
differential have vanishing image under its derivative.
-/

namespace ZilberPink.Coordinates.HorizontalFrame

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

variable {d r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {H F : Vec d → Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ} {G : Set (Mat r)} {φ : Mat r → Mat s}

theorem flagRank_le_kernel (hF : HorizontalFrame a H F)
    (hp : ∀ᶠ t in 𝓝 (0 : Vec d), Polarized w a Q (H t))
    (hG : RationalGroup G) (ht : ∀ᶠ t in 𝓝 (0 : Vec d), hodgeTorus w a (H t) ⊆ G)
    (hr : RegularHom G φ) (hc : ∀ᶠ t in 𝓝 (0 : Vec d),
      φ (torusOperator w a (H t) Complex.I) = φ (torusOperator w a (H 0) Complex.I)) :
    (flagRank a F : ℤ) ≤ Filtered.rank (parabolicSpace a (H 0)) (lieSpace hG ⊓ (fderiv ℂ φ 1).toLinearMap.ker) := by
  have hb := hp.self_of_nhds.basis
  obtain ⟨E, h₀, he, hker⟩ := hF.normalized hb
  have hd := he.flags.self_of_nhds.1
  let U := lieSpace hG ⊓ (fderiv ℂ φ 1).toLinearMap.ker
  have hm : (flagDerivative a E).range ≤ U.map (lowerCoordinates a (E 0)) := by
    rintro _ ⟨v, rfl⟩
    let f := horizontalArc w a H v
    let X : Mat r := fun i j => deriv (fun t : ℝ => f t i j) 0
    have hf := he.horizontalArc_analyticAt hp v
    have h0 : f 0 = 1 := horizontalArc_zero w a H v hb
    have hv : Tendsto (fun t : ℝ => (t : ℂ) • v) (𝓝 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.smul continuous_const :
        Continuous (fun t : ℝ => (t : ℂ) • v)).tendsto 0
    have hj := ht.self_of_nhds (torusOperator_mem w a _ hb (inv_ne_zero Complex.I_ne_zero))
    have hk := ht.self_of_nhds (torusOperator_mem w a _ hb Complex.I_ne_zero)
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ G ∧ φ (f t) = 1 := by
      filter_upwards [hv.eventually (ht.and (hp.and hc))] with t h
      have hi := h.1 (torusOperator_mem w a _ h.2.1.basis Complex.I_ne_zero)
      refine ⟨hG.mul_mem _ hi _ hj, ?_⟩
      have he0 : torusOperator w a (H 0) Complex.I * torusOperator w a (H 0) Complex.I⁻¹ = 1 := by
        simpa only [f, horizontalArc, Complex.ofReal_zero, zero_smul] using h0
      unfold f horizontalArc
      rw [hr.mul _ hi _ hj, h.2.2, ← hr.mul _ hk _ hj, he0, hr.one]
    have hl : X ∈ lie G := hG.real_deriv_mem_lie h0 (hnear.mono fun _ h => h.1) hf
    have hy : HasDerivAt f X 0 := by
      change HasDerivAt (fun t i j => f t i j) (fun i j => X i j) 0
      exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => (hf i j).differentiableAt.hasDerivAt
    have hh := ((hr.analyticAt (A := 1) (by simp)).differentiableAt.hasFDerivAt.restrictScalars ℝ)
    have hf' : HasDerivAt (φ ∘ f) (fderiv ℂ φ 1 X) 0 := hh.comp_hasDerivAt_of_eq 0 hy h0.symm
    have hc' : φ ∘ f =ᶠ[𝓝 0] fun _ => 1 := hnear.mono fun _ h => h.2
    have hz : fderiv ℂ φ 1 X = 0 := by rw [← hf'.deriv, hc'.deriv_eq, deriv_const]
    have hP := (lowerCoordinates_eq_zero_iff a (E 0) _ (isUnit_iff_ne_zero.mpr hd)).mpr
      (he.horizontalArc_mod_parabolic hp h₀ v)
    rw [map_sub, map_smul, lowerCoordinates_tangent hd, sub_eq_zero] at hP
    refine ⟨(2 : ℂ)⁻¹ • X, U.smul_mem _ ⟨hl, hz⟩, ?_⟩
    change lowerCoordinates a (E 0) X = (2 : ℂ) • flagDerivative a E v at hP
    rw [map_smul, hP, inv_smul_smul₀ two_ne_zero]
  rw [← flagRank_eq_of_flagKernel_eq hd hF.flags.self_of_nhds.1 hker, ← h₀, rank_eq_finrank_lowerCoordinates a hd]
  exact Int.ofNat_le.mpr (Submodule.finrank_mono hm)

end ZilberPink.Coordinates.HorizontalFrame
