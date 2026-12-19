import ZilberPink.DirichletDerivatives
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Weak maximum principle on compact planar sets
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set
open scoped Topology ContDiff
noncomputable section

variable {f g : ℂ → ℝ} {z : ℂ}

private theorem second_nonpos {q : ℝ → ℝ} (h : ContinuousAt q 0) (hm : IsLocalMax q 0) :
    deriv (deriv q) 0 ≤ 0 := by
  by_contra! hh
  have hn := isLocalMin_of_deriv_deriv_pos hh hm.deriv_eq_zero h
  have he : q =ᶠ[𝓝 0] fun _ => q 0 := (hm.and hn).mono fun _ hx => le_antisymm hx.1 hx.2
  have hd : deriv q =ᶠ[𝓝 0] 0 := by
    filter_upwards [eventually_eventually_nhds.mpr he] with x hx
    change q =ᶠ[𝓝 x] fun _ => q 0 at hx
    exact hx.deriv_eq.trans (deriv_const _ _)
  rw [hd.deriv_eq] at hh
  simp at hh

theorem lap_nonpos_of_localMax (hf : Smooth f z) (hm : IsLocalMax f z) : Weak.lap f z ≤ 0 := by
  have ht (v : ℂ) : D v (D v f) z ≤ 0 := by
    let L (t : ℝ) := z + t • v
    have hd (t : ℝ) : HasDerivAt L v t := by
      simpa only [one_smul] using ((hasDerivAt_id t).smul_const v).const_add z
    have hz : L 0 = z := by simp [L]
    have hl : Tendsto L (𝓝 0) (𝓝 z) := hz ▸ (hd 0).continuousAt.tendsto
    have he : deriv (f ∘ L) =ᶠ[𝓝 0] D v f ∘ L := by
      filter_upwards [hl.eventually hf.near] with t ht
      exact (ht.diff.hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
    have h : IsLocalMax (f ∘ L) 0 := by
      filter_upwards [hl.eventually hm] with t ht
      simpa only [Function.comp_apply,hz] using ht
    have hu := second_nonpos ((hz.symm ▸ hf.at.continuousAt).comp (hd 0).continuousAt) h
    have hb : DifferentiableAt ℝ (D v f) (L 0) := hz.symm ▸ (hf.D v).diff
    rw [he.deriv_eq,(hb.hasFDerivAt.comp_hasDerivAt 0 (hd 0)).deriv,hz] at hu
    exact hu
  exact add_nonpos (ht 1) (ht Complex.I)

theorem lap_congr (he : f =ᶠ[𝓝 z] g) : Weak.lap f z = Weak.lap g z := by
  have h (v : ℂ) : D v f =ᶠ[𝓝 z] D v g :=
    (eventually_eventually_nhds.mpr he).mono fun x (ht : f =ᶠ[𝓝 x] g) => DFunLike.congr_fun ht.fderiv_eq v
  exact congrArg₂ (· + ·) (DFunLike.congr_fun (h 1).fderiv_eq 1) (DFunLike.congr_fun (h Complex.I).fderiv_eq Complex.I)

theorem lap_linear (hf : Smooth f z) (hg : Smooth g z) (c : ℝ) :
    Weak.lap (f + c • g) z = Weak.lap f z + c * Weak.lap g z := by
  have hd {x : ℂ} {A B : ℂ → ℝ} (hA : Smooth A x) (hB : Smooth B x) (v : ℂ) :
      D v (A + c • B) x = D v A x + c * D v B x :=
    DFunLike.congr_fun (hA.diff.hasFDerivAt.add (hB.diff.hasFDerivAt.const_smul c)).fderiv v
  have ht (v : ℂ) : D v (D v (f + c • g)) z = D v (D v f) z + c * D v (D v g) z := by
    have he : D v (f + c • g) =ᶠ[𝓝 z] D v f + c • D v g :=
      (hf.near.and hg.near).mono fun _ h => hd h.1 h.2 v
    exact (DFunLike.congr_fun he.fderiv_eq v).trans (hd (hf.D v) (hg.D v) v)
  change D 1 (D 1 _) z + D Complex.I (D Complex.I _) z = (D 1 (D 1 _) z + D Complex.I (D Complex.I _) z) +
    c * (D 1 (D 1 _) z + D Complex.I (D Complex.I _) z)
  rw [ht,ht]
  ring

def planeSquare (z : ℂ) := z.re * z.re

theorem smooth_planeSquare : ContDiff ℝ ∞ planeSquare := Complex.reCLM.contDiff.mul Complex.reCLM.contDiff

theorem lap_planeSquare (z : ℂ) : Weak.lap planeSquare z = 2 := by
  have hd (v : ℂ) : D v planeSquare = fun x => (2 * v.re) * x.re := by
    funext x
    have hx := Complex.reCLM.hasFDerivAt (x := x)
    have he := DFunLike.congr_fun (hx.mul hx).fderiv v
    change D v planeSquare x = x.re * v.re + x.re * v.re at he
    rw [he]
    ring
  have he (v : ℂ) : D v (D v planeSquare) z = (2 * v.re) * v.re := by
    rw [hd]
    exact DFunLike.congr_fun ((Complex.reCLM.hasFDerivAt (x := z)).const_mul (2*v.re)).fderiv v
  change D 1 (D 1 _) z + D Complex.I (D Complex.I _) z = _
  rw [he,he]
  norm_num

theorem weak_maximum {S : Set ℂ} {b : ℝ} (hc : IsCompact S) (hf : ContinuousOn f S)
    (hb : ∀ x ∈ frontier S, f x ≤ b)
    (hh : ∀ x ∈ interior S, b < f x → Smooth f x ∧ 0 ≤ Weak.lap f x) :
    ∀ x ∈ S, f x ≤ b := by
  intro x hx
  by_contra! hx'
  obtain ⟨C,hC⟩ := hc.bddAbove_image smooth_planeSquare.continuous.continuousOn
  have h₀ : 0 ≤ planeSquare x := mul_self_nonneg _
  have hC' : 0 ≤ C := h₀.trans (hC (mem_image_of_mem _ hx))
  let c := (f x-b)/(C+1)
  have hp : 0 < c := div_pos (sub_pos.mpr hx') (by linarith)
  have he : c * (C+1) = f x-b := div_mul_cancel₀ _ (by linarith)
  let g := f + c • planeSquare
  have hg : ContinuousOn g S := hf.add (smooth_planeSquare.continuous.const_smul c).continuousOn
  obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn ⟨x,hx⟩ hg
  have ht : b < f y := by
    have hu : f x + c * planeSquare x ≤ f y + c * planeSquare y := hm hx
    have hv := mul_le_mul_of_nonneg_left (hC (mem_image_of_mem _ hy)) hp.le
    linarith only [he,hu,hv,hp,mul_nonneg hp.le h₀]
  have hi : y ∈ interior S := by
    by_contra hn
    exact ht.not_ge (hb _ ⟨subset_closure hy,hn⟩)
  obtain ⟨hs,hl⟩ := hh y hi ht
  have hq : Smooth planeSquare y := .of_forall fun _ => smooth_planeSquare.contDiffAt
  have hr : Smooth g y := hs.add (hq.mono fun _ h => h.const_smul c)
  have hu := lap_nonpos_of_localMax hr (hm.isLocalMax (mem_interior_iff_mem_nhds.mp hi))
  rw [show g = f + c • planeSquare from rfl,lap_linear hs hq c,lap_planeSquare] at hu
  linarith only [hl,hu,hp]

end
end ZilberPink.Energy.Dirichlet
