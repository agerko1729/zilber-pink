import ZilberPink.BKUFieldProjector
import ZilberPink.MHFiniteImage
import ZilberPink.TRRegularExtension
import ZilberPink.AREndHodge

/-!
# Lie kernels and the point Lie projector

An exponential arc in a Lie kernel projects to the identity.
Fixing the double-endomorphism vector of the point projector
implies preservation of its image under conjugation.
-/

namespace ZilberPink.Coordinates

open Matrix EndHodge Set Filter NormedSpace
open scoped Topology
noncomputable section

variable {r s : ℕ}

theorem Variation.normalizes_of_gradingVector_fixed {B : ModelObj} (V : Variation B.M r)
    (x : B.X) {T : Mat r} (hd : T.det ≠ 0)
    (ht : (action (action T)).mulVec (V.gradingVector x) = V.gradingVector x) :
    T ∈ normalizer (V.pointLieSpace x) := by
  let P := V.gradingProjector x
  have he := congrArg unpack ht
  change unpack ((pair (action T) (action T)⁻¹).mulVec (pack P.val)) = unpack (pack P.val) at he
  rw [unpack_mulVec,unpack_pack] at he
  have hc : P.val * action T = action T * P.val := by
    conv_lhs => rw [←he]
    rw [mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (action_det_ne hd)),mul_one]
  refine ⟨hd,fun X hx => ?_⟩
  have hv : pack X ∈ subspace (V.pointLieSpace x) := by rwa [mem_subspace,unpack_pack]
  have hm := P.lands ((action T).mulVec (pack X))
  rw [mulVec_mulVec,hc,←mulVec_mulVec,P.fixes _ hv] at hm
  change unpack ((pair T T⁻¹).mulVec (pack X)) ∈ V.pointLieSpace x at hm
  rwa [unpack_mulVec,unpack_pack] at hm

namespace AnchorSpread

variable {G : Set (Mat r)}

theorem exists_end {F : Mat r → Mat s} (hG : RationalGroup G) (h : RegularHom G F) :
    ∃ L : Mat r → Mat (s*s), RegularHom G L ∧ ∀ T ∈ G, L T = action (F T) := by
  let H := {T : Mat s | T.det ≠ 0}
  have hk : RegularHom H action := EndHodge.regularHom rational_GL
  obtain ⟨L,hL⟩ := RegularHom.exists_composite h.regular hk.regular
  obtain ⟨hu,he⟩ := hL hG h hk (fun _ ht => h.det_ne hG ht)
  exact ⟨L,hu,fun _ ht => he ht⟩

theorem exists_end_end {F : Mat r → Mat s} (hG : RationalGroup G) (h : RegularHom G F) :
    ∃ L : Mat r → Mat ((s*s)*(s*s)), RegularHom G L ∧ ∀ T ∈ G, L T = action (action (F T)) := by
  obtain ⟨K,hk,he⟩ := exists_end hG h
  obtain ⟨L,hl,hf⟩ := exists_end hG hk
  exact ⟨L,hl,fun T ht => (hf T ht).trans (congrArg action (he T ht))⟩

open scoped Matrix.Norms.Frobenius in
private theorem lie_of_exp {X : Mat r} (h : ∀ t : ℂ, exp (t • X) ∈ G) : X ∈ lie G := by
  refine ⟨fun t : ℂ => exp (t • X),by simp,Eventually.of_forall h,fun i j => ?_⟩
  let p := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  have ha : AnalyticAt ℂ (fun t : ℂ => exp (t • X)) 0 :=
    (exp_analytic _).comp (analyticAt_id.fun_smul analyticAt_const)
  have hd : HasDerivAt (fun t : ℂ => exp (t • X)) X 0 := by
    simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const X (0 : ℂ)
  exact ⟨(p.analyticAt _).comp ha,(p.hasFDerivAt.comp_hasDerivAt 0 hd).deriv⟩

open scoped Matrix.Norms.Elementwise in
theorem mem_lie_kernel {P : MTQuotient r s} (hG : RationalGroup G) (hp : RegularHom G P.l)
    {X : Mat r} (hx : X ∈ lieSpace hG) (h₀ : P.l X = 0) :
    X ∈ lie {T ∈ G | P.l T = 1} := by
  apply lie_of_exp
  intro t
  have ht := (lieSpace hG).smul_mem t hx
  refine ⟨hG.exp_mem ht,hp.exp_eq_one_of_deriv_eq_zero hG ht ?_⟩
  change fderiv ℂ P.l.toContinuousLinearMap 1 (t • X) = 0
  rw [P.l.toContinuousLinearMap.fderiv]
  change P.l (t • X) = 0
  rw [map_smul,h₀,smul_zero]

end AnchorSpread
end
end ZilberPink.Coordinates
