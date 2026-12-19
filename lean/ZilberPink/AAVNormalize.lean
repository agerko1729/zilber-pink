import ZilberPink.AAVNorm
import ZilberPink.ZLBridge
import ZilberPink.ZLExact

/-!
# Moving a gap point on its implicit sheet
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates Separation MvPolynomial
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x y : ℕ → Vec n}
    (N : MaximalSystem L u x) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x)

def tangentSpace (a : ℕ) : Submodule ℂ (Vec n) :=
  (free N.s).comap (atPoint (N.p a) (x a)).mulVecLin

def delta (a : ℕ) (w : Vec n) : Vec n :=
  normalized (N.p a) (x a) w - normalized (N.p a) (x a) (x a)

theorem delta_iff {a : ℕ} (h : ∀ i ∈ N.s, eval (x a) (N.p a i) = 0) (w : Vec n) :
    N.delta a w ∈ N.tangentSpace a ↔ ∀ i ∈ N.s, eval w (N.p a i) = 0 := by
  let A := atPoint (N.p a) (x a)
  change A.mulVec (A⁻¹.mulVec (values (N.p a) w) - A⁻¹.mulVec (values (N.p a) (x a))) ∈ free N.s ↔ _
  rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (N.det a)),Matrix.one_mulVec,Matrix.one_mulVec]
  exact ⟨fun hv i hi => (sub_eq_zero.mp (hv i hi)).trans (h i hi),
    fun hv i hi => sub_eq_zero.mpr ((hv i hi).trans (h i hi).symm)⟩

theorem delta_analytic (a : ℕ) (w : Vec n) : AnalyticAt ℂ (N.delta a) w :=
  (analytic_normalized _ _ _).fun_sub analyticAt_const

include hu hm hg in
theorem gap_of_negligible_delta (hy : NegligibleNorm L u g (fun a => x a - y a))
    (he : ∀ᶠ a in (L : Filter ℕ), N.delta a (y a) ∈ N.tangentSpace a) : Gap L u g y := by
  have hy' := (negligibleNorm_vec hu).mp hy
  intro q hq hz
  have hx : ∀ᶠ a in (L : Filter ℕ), eval (x a) (q a) = 0 := by
    apply hg q hq
    simpa only [sub_add_cancel] using ((hq.eval hu hm hy').2.add hu hz)
  filter_upwards [he,N.system.zero,N.local_zero hu.2 q hq hx,N.transfer hu hm hg hy'] with a he hh hz ht
  exact (ht _ hz).self_of_nhds ((N.delta_iff hh _).mp he)

include hu hm hg in
theorem negligible_derivative_delta (hy : NegligibleNorm L u g (fun a => x a - y a)) :
    NegligibleNorm L u g (fun a => fderiv ℂ (N.delta a) (y a) - ContinuousLinearMap.id ℂ (Vec n)) := by
  let A := fun a => atPoint (N.p a) (x a)
  let B := fun a => atPoint (N.p a) (y a)
  have ht (i j) := ((N.low_jac hu.2).entry i j).eval hu hm ((negligibleNorm_vec hu).mp hy)
  have hf : ¬ Negligible L u g (fun a => (A a).det) := by
    apply not_negligible_of_gap (.of_forall N.det)
    have he := hg _ ((N.low_jac hu.2).det hu.2)
    simp only [RingHom.map_det] at he
    exact he
  have hA := moderate_inv hu (A := A) (fun i j => (ht i j).1) (inv_of_not_negligible hf).2
  have hd := negligible_matMul_right hu (A := fun a => (A a)⁻¹) (B := fun a => A a - B a)
    hA (fun i j => (ht i j).2)
  have hz : NegligibleNorm L u g (fun a => (A a)⁻¹ * (A a - B a)) :=
    negligibleNorm_pi hu fun i => (negligibleNorm_vec hu).mpr (hd i)
  let H := LinearMap.toContinuousLinearMap (asOperator (n := n))
  have he := (ModerateNorm.of_tendsto hu (tendsto_const_nhds (x := H))).apply_small hu hz
  apply he.of_le
  refine .of_forall fun a => ?_
  have h₁ : asOperator (1 : Matrix (Fin n) (Fin n) ℂ) = ContinuousLinearMap.id ℂ (Vec n) :=
    ContinuousLinearMap.ext Matrix.one_mulVec
  change ‖_ - _‖ ≤ ‖asOperator ((A a)⁻¹ * (A a - B a))‖
  rw [mul_sub,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (N.det a)),map_sub,h₁,norm_sub_rev]
  unfold delta
  rw [fderiv_sub_const,fderiv_normalized]

end
end ZilberPink.Precision.Locus.MaximalSystem
