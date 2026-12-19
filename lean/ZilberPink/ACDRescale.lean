import ZilberPink.ACAWitness
import ZilberPink.PolarizedOrbit

/-!
# Rescaling to a polarizable limit

A real isometry can grow without bound. If the rescaled flags
converge to a polarized flag, their tensors passing the Hodge
test satisfy a uniform quadratic lower bound.
-/

namespace ZilberPink.Coordinates

open Filter Set Tensor
open scoped Topology

variable {r m k : ℕ}

namespace Tensor

theorem balanced_lower_near_frame {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B : Mat r} (hB : B ∈ polarizedFrames w a Q) (m k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ D in 𝓝 B, ∀ H, Polarized w a Q H →
      (∀ p, step a D p = step a H p) → ∀ u, star u = u → Balanced w a H u →
        ‖u‖^2 * ε ≤ (pair m k Q u u).re := by
  obtain ⟨A,ha,hp,hA⟩ := exists_continuous_weilForm hB
  have hc (i j : Word r m k) : Continuous (fun S : Mat r => rho m k S i j) := by
    apply continuousOn_univ.mp
    exact rho_continuousOn m k (fun u t => ((continuous_apply t).comp (continuous_apply u)).continuousOn) i j
  have ht : ContinuousAt (fun D => rho m k (A D)) B :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hc i j).continuousAt.comp ha
  obtain ⟨ε,hε,he⟩ := MetricCompact.quadratic_lower_bound (rho_posDef m k hp)
  refine ⟨ε,hε,?_⟩
  filter_upwards [hA,ht.eventually he] with D hD he H hH hf u hu hb
  refine (he u).trans_eq ?_
  change (dotProduct (star u) ((rho m k (A D)).mulVec u)).re = _
  rw [hD H hH hf,weilForm,rho_mul,← Matrix.mulVec_mulVec,hb.weil_fixed hH.basis,hu,
    rho_transpose,Matrix.dotProduct_transpose_mulVec]
  rfl

end Tensor

namespace Variation.LogFrameAt

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {l : Filter X} (D : V.LogFrameAt l)

/-- The rescaled flag has a polarizable limit in a fixed
frame chart. The rescaling is real and preserves the polarization. -/
def RescaledLimit (T : X → Mat r) : Prop :=
  ∃ (G : X → Mat r) (B : Mat r), B ∈ polarizedFrames V.weight V.label D.Q ∧ Tendsto G l (𝓝 B) ∧
    ∀ᶠ x in l, (T x).det ≠ 0 ∧ (T x).map (starRingEnd ℂ) = T x ∧
      (∀ v u, pairing D.Q ((T x).mulVec v) ((T x).mulVec u) = pairing D.Q v u) ∧
      ∀ p, step V.label (G x) p = step V.label (T x * D.F (D.t x) (D.L x)) p

variable {D} {T : X → Mat r}

theorem RescaledLimit.lower (h : D.RescaledLimit T) (m k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in l, ∀ u : Word r m k → ℂ, star u = u → D.Passes x u →
      ‖(rho m k (T x)).mulVec u‖^2 * ε ≤ (pair m k D.Q u u).re := by
  obtain ⟨G,B,hB,ht,h⟩ := h
  obtain ⟨ε,hε,he⟩ := balanced_lower_near_frame hB m k
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,ht.eventually he,D.transport] with x hx he hc u hu hp
  obtain ⟨hd,hr,hQ,hs⟩ := hx
  obtain ⟨hd',e,he'⟩ := hc
  let H := e.l * V.H x x
  have hH : Polarized V.weight V.label D.Q H := (V.polarized x x (V.covers x)).transport_isometry e he'.2.1
  have hH' : Polarized V.weight V.label D.Q (T x * H) :=
    hH.of_positive_similitude hd hr ⟨1,zero_lt_one,by simpa using hQ⟩
  have hstep (p) : step V.label (T x * D.F (D.t x) (D.L x)) p = step V.label (T x * H) p := by
    have hh : step V.label (D.F (D.t x) (D.L x)) p = step V.label H p :=
      (he'.2.2 p).symm.trans (columnSpace_mul ..).symm
    exact (columnSpace_mul ..).trans ((congrArg (Set.image (T x).mulVec) hh).trans (columnSpace_mul ..).symm)
  let v := (rho m k (T x)).mulVec u
  have hv : star v = v := by
    have ht : star v = ((rho m k (T x)).map (starRingEnd ℂ)).mulVec (star u) :=
      funext fun i => (starRingEnd ℂ).map_mulVec _ u i
    rwa [rho_real m k hr,hu] at ht
  have hb : Balanced V.weight V.label (T x * H) v :=
    (balanced_iff_adjugate_of_twist hH' hd' hd hstep hv one_ne_zero (one_smul ℂ _).symm).mpr hp
  exact (he _ hH' (fun p => (hs p).trans (hstep p)) v hv hb).trans_eq (congrArg Complex.re (pair_isometry m k hQ u u))

end Variation.LogFrameAt
end ZilberPink.Coordinates
