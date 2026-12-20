import ZilberPink.GaugeFamilyActive
import ZilberPink.GaugeFamilyModel
import ZilberPink.GaugeFamilyCongruence

/-!
# Arithmetic approximations on the prescribed monodromy level
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

namespace GaugeFamily

variable {g k : ℕ} {s t : Vec k}

variable {S : Set (Path x x)} {W : Slots d l → Ring h} {D : Finset ℂ} {y : Vec n}

/-- The target connection is arithmetic. Its marking, the original
basis, the filtration and any auxiliary parameters need not be. -/
theorem return_approx (hI : Saturated (markingSlots h r) p) (hy : Good C y)
    (hp : ∀ p ∈ D, IsAlgebraic ℚ p) (hd : scalarPart (active C (basis W) y) = polePolynomial D)
    (hl : (framePart (active C (basis W) y)).det ≠ 0) (hs : MovingTests D x S)
    (h : HasGauge D (fun u => system d l (active C (basis W) y,u)) x.val) :
    ∃ᶠ z in 𝓝 y, (∀ i, IsAlgebraic ℚ (source C z i)) ∧ scalarPart (active C (basis W) z) = polePolynomial D ∧
      returns S (active C (basis W)) z = returns S (active C (basis W)) y := by
  obtain ⟨B,Q,T,b,e,hB,hQ,hb,hF,hn⟩ := h
  obtain ⟨k,s,π,Z,U,hπ,hZ,hU⟩ := enlarge_aux (C.g y) Q T
  let F := fun t => overPoles D e (atBase U t)
  let M := FrameTuple.matrix _ _ (C.g y)
  let Y := F s x.val * M
  let K := fun t => (F t x.val)⁻¹ * Y
  rw [← hU] at hn hF
  rw [← hZ] at hQ hb
  change (F s x.val).det ≠ 0 at hn
  have hY : Y.det ≠ 0 := by
    rw [show Y = F s x.val * M from rfl,det_mul]
    exact mul_ne_zero hn hl
  have hK : K s = M := nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn)
  have h₀ := reframe_center hπ hK
  have hV : Continuous (fun t => F t x.val) := continuous_marked U D e x.val
  have hC : ContinuousAt K s := ((FormCorrection.inv_at hn).comp_of_eq hV.continuousAt rfl).mul continuousAt_const
  have ht : ∀ᶠ t in 𝓝 s, F t x.val * K t = Y :=
    (hV.matrix_det.continuousAt.eventually_ne hn).mono fun _ h => mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr h)
  rw [active_embed h₀,scalar_mark] at hd
  simp only [active_embed h₀,system_mark] at hF
  have h₁ := return_embed h₀ hd hs hB hF ht.self_of_nhds hY
  apply (reframe_approx π hI hy hπ hC hK ht).mono
  rintro z ⟨hz,t,ht,hsp,hg⟩
  obtain ⟨hD,he⟩ := transfer_gauge hsp hp hd hQ hb hF
  refine ⟨hz,?_,(return_embed hg hD hs hB he ht hY).trans h₁.symm⟩
  rw [active_embed hg,scalar_mark,hD]

end GaugeFamily

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
