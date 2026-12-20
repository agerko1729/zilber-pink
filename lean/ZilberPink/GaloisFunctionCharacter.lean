import ZilberPink.GaloisFunctionStable
import ZilberPink.ScottOrdinary
import ZilberPink.FrickeHodge
import ZilberPink.PowerTraceVariation

/-! Dyadic characters on the pointed plane and descent from their power traces. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine Arithmetic Trace

abbrev mark {P : Finset ℂ} (x : punctured P) : AffineLine.Space P := of x.val x.property

variable {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r) (x : punctured P)

def character : Completed x → ℚ_[2] := matrixTrace (V.dyadicPi (mark x)) ∘ (planeEquiv (mark x)).symm

theorem continuous_character : Continuous (character V x) :=
  (V.continuous_matrixTrace _).comp (planeEquiv_symm_continuous _)

theorem character_eta (f : ℚ_[2] →+* ℂ) (g : Loops x) :
    f (character V x (eta _ g)) = (V.loopMatrices (classicalLine P) x g).trace := by
  obtain ⟨a,rfl⟩ := (planeLoops_bijective (mark x)).2 g
  have he : eta _ (planeLoops (mark x) a) = planeEquiv (mark x) (eta _ a) := (completedMap_eta _ _).symm
  change f (matrixTrace (V.dyadicPi (mark x)) ((planeEquiv (mark x)).symm (eta (Loops (planePoint (mark x))) (planeLoops (mark x) a)))) = _
  rw [he,MulEquiv.symm_apply_apply,matrixTrace,AddMonoidHom.map_trace,V.map_dyadicPi_eta,←planeLoops_matrix]
  rfl

variable (hp : ∀ z ∈ P, IsAlgebraic ℚ z) (hx : IsAlgebraic ℚ x.val)

theorem finite_plane_iff {K : Type} (χ : (model P).LoopCompletion (mark x) → K) :
    (traceOrbit (galoisAction hp hx) (χ ∘ (planeEquiv (mark x)).symm)).Finite ↔
    (traceOrbit (AffineLine.galoisAction hp (x:=mark x) hx) χ).Finite := by
  let e := planeEquiv (mark x)
  constructor
  · intro h
    refine (h.image (fun u => u ∘ e)).subset ?_
    rintro _ ⟨g,rfl⟩
    exact ⟨_,mem_range_self g,rfl⟩
  intro h
  refine (h.image (fun u => u ∘ e.symm)).subset ?_
  rintro _ ⟨g,rfl⟩
  refine ⟨_,mem_range_self g,funext fun a => ?_⟩
  change χ (e.symm (galoisAction hp hx g (e (e.symm a)))) = _
  rw [e.apply_symm_apply]
  rfl

theorem stable_character_iff : Stable (character V x) ↔
    (traceOrbit (AffineLine.galoisAction hp (x:=mark x) hx) (matrixTrace (V.dyadicPi (mark x)))).Finite :=
  (stable_iff_finite hp hx (continuous_character V x)).trans (finite_plane_iff x hp hx _)

include hp hx in
theorem stable_of_power {m : ℕ} (hm : 0 < m) (h : Stable (fun a => character V x (a^m))) :
    Stable (character V x) := by
  apply (stable_character_iff V x hp hx).mpr
  apply (V.finite_dyadic_iff_power (smooth P) (galoisAction_apply_continuous hp hx) hm).mpr
  apply Submodule.fg_span
  apply (finite_plane_iff x hp hx _).mp
  have he : Tannakian.powerTrace m (V.dyadicPi (mark x)) ∘ (planeEquiv (mark x)).symm =
      fun a => character V x (a^m) := by
    funext a
    exact congrArg (matrixTrace (V.dyadicPi (mark x))) (map_pow (planeEquiv (mark x)).symm a m).symm
  exact he.symm ▸ h.finite hp hx

end
end ZilberPink.RiemannCover
