import ZilberPink.HodgeResidueConnection
import ZilberPink.EAInverse

/-! Native flat charts on the parameter plane. -/

namespace ZilberPink.Coordinates

open Filter Matrix HodgeMinors
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} {z : ℂ}

namespace PlaneVariation

def Curve (M : ProjectiveModel X n) (P : Finset ℂ) (f : ℂ → X) : Prop :=
  ∀ z ∉ P, M.HolomorphicCurveAt f z

theorem Curve.near (hf : Curve M P f) (hn : z ∉ P) {Q : X → Prop} (h : M.Near (f z) Q) :
    ∀ᶠ t in 𝓝 z, Q (f t) :=
  (hf z hn).continuousAt.eventually ((M.eventually_point_iff (f z) (fun u => Q (M.value u))).mpr h)

end PlaneVariation

namespace Variation

variable (V : Variation M d)

def nativeChart (P : Finset ℂ) (f : ℂ → X) (i : X) : Set ℂ := {z | z ∉ P ∧ f z ∈ V.patch i}

theorem nativeChart_open (hf : PlaneVariation.Curve M P f) (i : X) : IsOpen (V.nativeChart P f i) := by
  refine isOpen_iff_mem_nhds.mpr fun z ⟨hn,hi⟩ => ?_
  exact (P.finite_toSet.isClosed.isOpen_compl.eventually_mem hn).and (hf.near hn (V.openPatch _ _ hi))

def nativeBasis (f : ℂ → X) (i : X) (z : ℂ) := (V.patchMatrix i (f z))⁻¹

theorem nativeBasis_det {i : X} (h : z ∈ V.nativeChart P f i) : (V.nativeBasis f i z).det ≠ 0 :=
  ((V.patchMatrix i (f z)).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr (V.patchMatrix_det h.2))).ne_zero

theorem nativeBasis_flat (hf : PlaneVariation.Curve M P f) {i : X} (h : z ∈ V.nativeChart P f i) :
    V.localBasis f (V.nativeBasis f i) z =ᶠ[𝓝 z] (fun _ => V.nativeBasis f i z) := by
  filter_upwards [(V.nativeChart_open hf i).eventually_mem h,hf.near h.1 (V.openPatch _ _ (V.covers (f z))),
    hf.near h.1 (V.locallyConstant (f z) i (f z) (V.covers _) h.2)] with t ht hz he
  have he' (u : ℂ) (hu : f u ∈ V.patch i) :
      V.nativeBasis f i u = (V.change (f u) i (f u)).map (Int.castRingHom ℂ) :=
    inv_eq_right_inv (V.transition hu (V.covers _)).lv
  rw [localBasis,he' _ ht.2,he' _ h.2,patchMatrix,← Matrix.map_mul,V.cocycle _ _ _ _ hz (V.covers _) ht.2,he]

theorem analytic_transition_of_localBasis (hf : PlaneVariation.Curve M P f) (hn : z ∉ P)
    {B C : ℂ → Mat d} (hb : (B z).det ≠ 0) (hB : AnalyticAt ℂ (V.localBasis f B z) z)
    (hC : AnalyticAt ℂ (V.localBasis f C z) z) : AnalyticAt ℂ (fun t => (B t)⁻¹ * C t) z := by
  have hd : (V.localBasis f B z z).det ≠ 0 := by rwa [localBasis_self]
  refine (analytic_matrix_mul ((analytic_inv_frame_at hd).comp hB) hC).congr ?_
  filter_upwards [hf.near hn (V.openPatch _ _ (V.covers (f z)))] with t ht
  simp only [Function.comp_apply,localBasis,Matrix.mul_inv_rev]
  rw [← mul_assoc,mul_assoc (B t)⁻¹,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (V.patchMatrix_det ht)),mul_one]

end Variation
end
end ZilberPink.Coordinates
