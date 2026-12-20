import ZilberPink.MotionSitesSplit
import ZilberPink.RemarkingTransport
import ZilberPink.ModularDescentElliptic

/-!
# Invariance of the trace test under shifts and lattice changes
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian OrbitDescent.Jet Matrix AffineLine ModularDescent FilteredLine.LineJet
open scoped MatrixGroups Matrix.Norms.Frobenius
namespace EllipticMotion
variable {P : Finset ℂ} (U : UpperCharts (model P)) {x : ℂ}

open unitInterval Fuchsian.Infinitesimal Fuchsian.Infinitesimal.Equations.Filtered
variable {r : ℕ} {V W : Variation (model P) r} {a : PathCover.punctured P}

theorem same_loops (h : V.change = W.change) : V.EqualLoopTraces W := by
  intro z γ
  let K := fun t : I => (W.transportAlong γ t)⁻¹ * V.transportAlong γ t
  have hc : IsLocallyConstant K := by
    refine (IsLocallyConstant.iff_eventually_eq K).mpr fun t => ?_
    filter_upwards [V.transportAlong_near γ t,W.transportAlong_near γ t] with u hv hw
    obtain ⟨hv,he⟩ := hv
    obtain ⟨hw,hf⟩ := hw
    have ht : V.transition hv (V.covers _) = W.transition hw (W.covers _) := by
      apply RationalChange.eq_of_left_eq
      change (V.change _ _ _).map (Int.castRingHom ℂ) = (W.change _ _ _).map (Int.castRingHom ℂ)
      rw [h]
    change V.transition hv (V.covers _) * _ = _ at he
    change W.transition hw (W.covers _) * _ = _ at hf
    unfold K
    rw [←he,←hf,ht,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  have he : (W.transportChange γ)⁻¹ * V.transportChange γ = 1 := by
    simpa only [K,Variation.transportAlong_zero,Variation.transportAlong_one,inv_mul_cancel]
      using hc.apply_eq_of_preconnectedSpace 1 0
  rw [inv_mul_eq_one.mp he]

theorem of_same (h : OmitsDisks W a) (hc : V.change = W.change) : OmitsDisks V a :=
  (ScottMotion.omission_of_equal_rank rfl (same_loops hc)).mpr h

theorem of_remarking {z : Space P} (D : V.ReferenceLattice z) (h : OmitsDisks (D.variation (smooth P)) a) :
    OmitsDisks V a := by
  have he : (D.variation (smooth P)).EqualLoopTraces V := by
    intro t γ
    rw [D.transportChange (smooth P) γ,RationalChange.mul_l,RationalChange.mul_l,Matrix.trace_mul_comm,
      ←mul_assoc,←RationalChange.mul_l,inv_mul_cancel]
    exact congrArg Matrix.trace (one_mul _)
  exact (ScottMotion.omission_of_equal_rank rfl he).mp h
end EllipticMotion
end
end ZilberPink.Legendre
