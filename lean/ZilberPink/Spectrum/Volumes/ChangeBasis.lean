import ZilberPink.Spectrum.Adelic.Disk
import Mathlib.Analysis.Convex.Slope
import ZilberPink.Spectrum.Volumes.Pivots

/-!
# Convexity under exponential scaling of rows

Along a holomorphic family of diagonal exponentials the log price
only depends on the real part of the parameter. Disk comparison
then gives convexity. This is a step toward the determinant rule
of OpenAI, *Adelic comparison for tensors and Hodge filtrations*, §B1.
-/

namespace ZilberPink.Spectrum
noncomputable section
open Set Filter
open scoped Topology

/-- If a continuous function of the real part satisfies disk
comparison, it is convex. A failure of convexity would give
an interior contact from above with a strictly concave quadratic. -/
theorem convex_of_disk_comparison (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ (t r : ℝ) (g : ℂ → ℂ), Differentiable ℂ g →
      (∀ z, ‖z‖ = 1 → f (t+r*z.re) ≤ (g z).re) → f t ≤ (g 0).re) :
    ConvexOn ℝ univ f := by
  refine convexOn_of_slope_mono_adjacent convex_univ ?_
  intro x y z _ _ hxy hyz
  by_contra! hi
  obtain ⟨a,hz,hx⟩ := exists_between hi
  rw [div_lt_iff₀ (sub_pos.mpr hyz)] at hz
  rw [lt_div_iff₀ (sub_pos.mpr hxy)] at hx
  let p (e u : ℝ) := f u - a*u + e*u^2
  have hc (u : ℝ) : ContinuousAt (fun e => p e u) 0 := by unfold p; fun_prop
  have hu (u : ℝ) (hh : f u - a*u < f y - a*y) :
      ∀ᶠ e in 𝓝[>] (0:ℝ), p e u < p e y :=
    ((hc u).eventually_lt (hc y) (by simpa [p] using hh)).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,h₁,h₂⟩ := (he.and ((hu x (by linarith)).and (hu z (by linarith)))).exists
  have hp : Continuous (p e) := by unfold p; fun_prop
  have hy : y ∈ Icc x z := ⟨hxy.le,hyz.le⟩
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨y,hy⟩ hp.continuousOn
  have hl : x < t := lt_of_le_of_ne ht.1 fun hxt => (h₁.trans_le (hm hy)).ne (congrArg _ hxt)
  have hr : t < z := lt_of_le_of_ne ht.2 fun htz => (h₂.trans_le (hm hy)).ne (congrArg _ htz.symm)
  let r := min (t-x) (z-t)
  have hpos : 0 < r := lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)
  let c := e*r^2/2
  have hcp : 0 < c := by unfold c; positivity
  let g (w : ℂ) := ((f t - c : ℝ) : ℂ) + (((a - 2*e*t)*r : ℝ) : ℂ)*w - (c : ℂ)*w*w
  have hb (w : ℂ) (hw : ‖w‖ = 1) : f (t+r*w.re) ≤ (g w).re := by
    have hi : |r*w.re| ≤ r := by
      rw [abs_mul,abs_of_pos hpos]
      exact mul_le_of_le_one_right hpos.le ((Complex.abs_re_le_norm w).trans_eq hw)
    have hj : t+r*w.re ∈ Icc x z := by
      obtain ⟨h₃,h₄⟩ := abs_le.mp hi
      have h₅ : r ≤ t-x := min_le_left _ _
      have h₆ : r ≤ z-t := min_le_right _ _
      constructor <;> linarith
    have hsq : w.re*w.re + w.im*w.im = 1 := by
      rw [← Complex.normSq_apply,← Complex.sq_norm,hw,one_pow]
    have heq : (g w).re - f (t+r*w.re) = p e t - p e (t+r*w.re) := by
      simp only [g,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,p,c]
      linear_combination (e*r^2/2)*hsq
    exact sub_nonneg.mp (heq.symm ▸ sub_nonneg.mpr (hm hj))
  have hh := h t r g (by unfold g; fun_prop) hb
  simp only [g,mul_zero,add_zero,sub_zero,Complex.ofReal_re] at hh
  linarith

namespace Raw
variable {ι : Type} (X : Raw ι ℂ) (i : ι) (a : X.site i → ℝ)

def expRow (z : ℂ) := X.replace fun x => Complex.exp ((a (x i) : ℂ) * z) * X.val x

theorem expRow_ne (z : ℂ) (hX : X.val ≠ 0) : (X.expRow i a z).val ≠ 0 := by
  intro h
  apply hX
  funext x
  exact (mul_eq_zero.mp (congrFun h x)).resolve_left (Complex.exp_ne_zero _)

end Raw

namespace Adelic.Evaluation
open NumberField Operator
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (C : Config ℂ) (v : InfinitePlace K)

private theorem unitRow_le (X : Raw C.leg ℂ) (i : C.leg) (b : X.site i → ℂ)
    (hb : ∀ j, ‖b j‖ = 1) (u w : X.Index → ℂ) (he : ∀ x, w x = b (x i) * u x) :
    U.complexPrice ht hw C v (X.replace w) ≤ U.complexPrice ht hw C v (X.replace u) := by
  classical
  let d (j : C.leg) (y : X.site j) : ℂ := if h : j = i then b (h ▸ y) else 1
  let M j (y x : X.site j) := d j y * if x = y then 1 else 0
  have hd j y : ‖d j y‖ = 1 := by unfold d; split <;> simp [hb]
  have hm j : ComplexBound (M j) 1 := by
    intro z
    have ha y : act (M j) z y = d j y * z y := by
      change ∑ x, (d j y * if x = y then 1 else 0) * z x = _
      simp
    simp only [ha,norm_mul,hd,one_mul,one_pow,le_refl]
  have hy (y : X.Index) : w y = ∑ x, (∏ j, M j (y j) (x j)) * u x := by
    have hprod : ∏ j, d j (y j) = b (y i) := by simp [d]
    simp only [M,Finset.prod_mul_distrib,hprod,mul_assoc,← Finset.mul_sum,he]
    exact congrArg (b (y i) * ·) ((X.replace u).eval_delta y).symm
  simpa only [Finset.prod_const_one,Real.one_rpow,mul_one] using
    U.complex_operators ht hw C v (X.replace u) (X.replace w) M hy
      (fun _ => 1) (fun _ => zero_le_one) hm

/-- Multiplying the entries on one leg by phases preserves the price. -/
theorem complex_unitRow (X : Raw C.leg ℂ) (i : C.leg) (b : X.site i → ℂ)
    (hb : ∀ j, ‖b j‖ = 1) :
    U.complexPrice ht hw C v (X.replace (fun x => b (x i) * X.val x)) =
      U.complexPrice ht hw C v X := by
  let w x := b (x i) * X.val x
  refine le_antisymm (U.unitRow_le ht hw C v X i b hb X.val w (fun _ => rfl)) ?_
  refine U.unitRow_le ht hw C v X i (fun j => (b j)⁻¹) (fun j => by rw [norm_inv,hb,inv_one])
    w X.val fun x => ?_
  have hz : b (x i) ≠ 0 := norm_ne_zero_iff.mp ((hb _).trans_ne one_ne_zero)
  exact (inv_mul_cancel_left₀ hz _).symm

theorem complex_expRow_re (X : Raw C.leg ℂ) (i : C.leg) (a : X.site i → ℝ) (z : ℂ) :
    U.complexPrice ht hw C v (X.expRow i a z) =
      U.complexPrice ht hw C v (X.expRow i a z.re) := by
  let Y := X.expRow i a z.re
  let b (j : X.site i) := Complex.exp ((a j : ℂ) * (z - z.re))
  have hb j : ‖b j‖ = 1 := by simp [b,Complex.norm_exp,Complex.mul_re]
  have he : X.expRow i a z = Y.replace (fun x => b (x i) * Y.val x) := by
    apply congrArg X.replace
    funext x
    change Complex.exp (_ * z) * X.val x =
      Complex.exp (_ * (z-z.re)) * (Complex.exp (_ * z.re) * X.val x)
    rw [← mul_assoc,← Complex.exp_add,mul_sub,sub_add_cancel]
  rw [he]
  exact U.complex_unitRow ht hw C v Y i b hb

theorem convex_expRow (X : Raw C.leg ℂ) (hX : X.val ≠ 0) (i : C.leg) (a : X.site i → ℝ) :
    ConvexOn ℝ univ (fun t : ℝ => Real.log (U.complexPrice ht hw C v (X.expRow i a t))) := by
  let P := U.complexPrice ht hw C v
  have hp (z : ℂ) : 0 < P (X.expRow i a z) := U.complex_pos ht hw C v (X.expRow_ne i a z hX)
  have hc : Continuous (fun t : ℝ => P (X.expRow i a t)) := by
    refine (U.complex_continuous ht hw C v X).comp (continuous_pi fun x => ?_)
    change Continuous (fun t : ℝ => Complex.exp ((a (x i) : ℂ) * t) * X.val x)
    fun_prop
  apply convex_of_disk_comparison _ (hc.log fun t => (hp t).ne')
  intro t r g hg hb
  let f (x : X.Index) (z : ℂ) := Complex.exp ((a (x i) : ℂ) * (t+r*z)) * X.val x
  have hf x : Differentiable ℂ (f x) := by unfold f; fun_prop
  have he z : P (X.replace (fun x => f x z)) = P (X.expRow i a ((t+r*z.re : ℝ) : ℂ)) := by
    have h := U.complex_expRow_re ht hw C v X i a (t+r*z)
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      using h
  have hl (z : ℂ) (hz : ‖z‖ = 1) : P (X.replace (fun x => f x z)) ≤ Real.exp (g z).re := by
    rw [he]
    exact (Real.log_le_iff_le_exp (hp _)).mp (hb z hz)
  have h := U.holomorphic_majorant ht hw C v X f (fun x => (hf x).differentiableOn)
    (fun x => (hf x).continuous.continuousOn) g hg.differentiableOn hg.continuous.continuousOn
    hl (w:=0) (by simp)
  apply (Real.log_le_iff_le_exp (hp t)).mpr
  change P (X.replace (fun x => f x 0)) ≤ _ at h
  rwa [he,Complex.zero_re,mul_zero,add_zero] at h

end Adelic.Evaluation

end
end ZilberPink.Spectrum

/-!
## Changing coordinates on one leg

A matrix on a chosen leg multiplies each column of entries
with all other indices held fixed. Its Euclidean operator
norm controls the increase of the local price.
-/

namespace ZilberPink.Spectrum
noncomputable section
open Function

namespace Raw
variable {ι : Type} [DecidableEq ι] (X : Raw ι ℂ) (i : ι)

def actRow (G : Matrix (X.site i) (X.site i) ℂ) : Raw ι ℂ :=
  X.replace fun x => ∑ j, G (x i) j * X.val (update x i j)

theorem actRow_mul (G H : Matrix (X.site i) (X.site i) ℂ) :
    X.actRow i (G*H) = (X.actRow i H).actRow i G := by
  apply congrArg X.replace
  funext x
  change (∑ j, (G*H) (x i) j * X.val (update x i j)) =
    ∑ k, G (x i) k * ∑ j, H (update x i k i) j * X.val (update (update x i k) i j)
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc,update_self,update_idem]
  rw [Finset.sum_comm]

variable [DecidableEq (X.site i)]

theorem actRow_diagonal (d : X.site i → ℂ) :
    X.actRow i (Matrix.diagonal d) = X.replace (fun x => d (x i) * X.val x) := by
  apply congrArg X.replace
  funext x
  simp [Matrix.diagonal_apply]

theorem actRow_one : X.actRow i 1 = X := by
  rw [← Matrix.diagonal_one,actRow_diagonal]
  simp only [one_mul]
  rfl

theorem actRow_ne (G : Matrix (X.site i) (X.site i) ℂ) (hG : G.det ≠ 0) (hX : X.val ≠ 0) :
    (X.actRow i G).val ≠ 0 := by
  intro hz
  have he : ((X.actRow i G).actRow i (G⁻¹ : Matrix (X.site i) (X.site i) ℂ)).val = 0 := by
    funext x
    change ∑ j, G⁻¹ (x i) j * (X.actRow i G).val (update x i j) = 0
    simp only [hz,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  rw [← actRow_mul,Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG),actRow_one] at he
  exact hX he

end Raw

namespace Adelic.Evaluation
open NumberField Operator
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (C : Config ℂ) (v : InfinitePlace K)
    (X : Raw C.leg ℂ) (i : C.leg) (G : Matrix (X.site i) (X.site i) ℂ)

theorem complex_actRow {b : ℝ} (hb : 0 ≤ b) (hG : ComplexBound G b) :
    U.complexPrice ht hw C v (X.actRow i G) ≤ U.complexPrice ht hw C v X * b^τ := by
  classical
  let M (j : C.leg) : X.site j → X.site j → ℂ :=
    if h : j = i then h.symm ▸ G else fun y x => if x = y then 1 else 0
  let B (j : C.leg) := if j = i then b else 1
  have hB j : 0 ≤ B j := by unfold B; split <;> positivity
  have hM j : ComplexBound (M j) (B j) := by
    by_cases h : j = i
    · subst j
      simpa [M,B] using hG
    intro u
    simp [M,B,h,act]
  let r := (Equiv.piSplitAt i X.site).symm
  let rest (y : X.Index) (j : {j // j ≠ i}) := y j.val
  have hm (y : X.Index) (a : X.site i) (z : ∀ j : {j // j ≠ i}, X.site j.val) :
      ∏ j, M j (y j) (r (a,z) j) = if z = rest y then G (y i) a else 0 := by
    have hj (j : {j // j ≠ i}) :
        M j.val (y j.val) (r (a,z) j.val) = if z j = rest y j then 1 else 0 := by
      simp [M,r,j.property,rest]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    simp_rw [hj]
    rw [Fintype.prod_ite_zero]
    simp [M,r,← funext_iff]
  have he (y : X.Index) :
      (X.actRow i G).val y = ∑ x, (∏ j, M j (y j) (x j)) * X.val x := by
    rw [← r.sum_comp,Fintype.sum_prod_type]
    simp only [hm,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    rfl
  have hp : ∏ j, B j = b := by simp [B]
  simpa only [hp] using U.complex_operators ht hw C v X (X.actRow i G) M he B hB hM

theorem complex_actRow_norm :
    U.complexPrice ht hw C v (X.actRow i G) ≤ U.complexPrice ht hw C v X * (euclideanNorm G)^τ :=
  U.complex_actRow ht hw C v X i G (euclideanNorm_nonneg G)
    ((complexBound_iff G (euclideanNorm_nonneg G)).mpr le_rfl)

end Adelic.Evaluation
end
end ZilberPink.Spectrum

/-!
## Changing the hub basis of a tensor with a finite volume

The inverse operator supplies a lower bound for the normalized
prices at every positive hub distance. Hub transport then gives
a finite limit for each invertible change of basis.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Filter
open scoped Topology
open private complex_hub from ZilberPink.Spectrum.Volumes.Pivots
noncomputable section

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (A : Placement κ ℂ)
    (v : InfinitePlace K) (X : Raw (Option κ) ℂ)

def hubLog (a : ℝ) := Real.log (U.complexPrice ht hw (A.config a) v X) -
  (a+τ/2)*Real.log (Fintype.card (X.site none))

def hubVolume := limUnder atTop (U.hubLog ht hw A v X)

local notation "L" => U.hubLog ht hw A v
local notation "V" => U.hubVolume ht hw A v

include hd in
theorem hubLog_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : L X b ≤ L X a := by
  unfold hubLog
  linarith only [complex_hub U ht hw hd A v ha hab X]

variable [DecidableEq (X.site none)]
    (G : Matrix (X.site none) (X.site none) ℂ)
    (hG : G.det ≠ 0) (hX : X.val ≠ 0)

include hG hX in
theorem hubLog_actRow (a : ℝ) :
    L (X.actRow none G) a ≤ L X a + τ*Real.log (max 1 (Operator.euclideanNorm G)) := by
  let b := max 1 (Operator.euclideanNorm G)
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  have h := U.complex_actRow ht hw (A.config a) v X none G hb.le
    ((Operator.complexBound_iff G hb.le).mpr (le_max_right _ _))
  have hp := Real.log_le_log (U.complex_pos ht hw (A.config a) v (X.actRow_ne none G hG hX)) h
  rw [Real.log_mul (U.complex_pos ht hw (A.config a) v hX).ne'
    (Real.rpow_pos_of_pos hb τ).ne', Real.log_rpow hb] at hp
  unfold hubLog
  change _ - (a+τ/2)*Real.log (Fintype.card (X.site none)) ≤ _ + τ*Real.log b
  linarith only [hp]

include hd hG hX in
theorem hubVolume_actRow_limit {c : ℝ} (hc : Tendsto (L X) atTop (𝓝 c)) :
    Tendsto (L (X.actRow none G)) atTop (𝓝 (V (X.actRow none G))) := by
  let Y := X.actRow none G
  letI : DecidableEq (Y.site none) := (inferInstance : DecidableEq (X.site none))
  let H : Matrix (X.site none) (X.site none) ℂ := G⁻¹
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG
  have hg : (G⁻¹).det ≠ 0 := by simp [Matrix.det_nonsing_inv,hG]
  have he : Y.actRow none H = X := by
    dsimp only [Y,H]
    rw [← Raw.actRow_mul, Matrix.nonsing_inv_mul G hu, Raw.actRow_one]
  have hY : Y.val ≠ 0 := X.actRow_ne none G hG hX
  have hl (a : ℝ) (ha : 0 < a) :
      c - τ*Real.log (max 1 (Operator.euclideanNorm H)) ≤ L Y a := by
    have hle := le_of_tendsto hc ((eventually_ge_atTop a).mono fun _ hb => U.hubLog_mono ht hw hd A v X ha hb)
    have hm := U.hubLog_actRow ht hw A v Y H hg hY a
    rw [he] at hm
    exact sub_le_iff_le_add.mpr (hle.trans hm)
  obtain ⟨f,hf⟩ := Thermal.exists_volume (fun a (_ : Unit) => L Y a)
    (fun ha hab _ => U.hubLog_mono ht hw hd A v Y ha hab) (fun _ => ⟨_,hl⟩)
  change Tendsto (L Y) atTop (𝓝 (limUnder atTop (L Y)))
  rw [(hf ()).limUnder_eq]
  exact hf ()

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Convexity of the volume in the logarithmic row weights

An affine upper bound on the whole real line determines both
slopes of a convex function there.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Filter
open scoped Topology
noncomputable section

theorem linear_of_convex_bound {f : ℝ → ℝ} (h : ConvexOn ℝ Set.univ f) {b c : ℝ}
    (hb : ∀ t, f t ≤ b + c*t) (t : ℝ) : f t = f 0 + c*t := by
  have ha (x y : ℝ) : f x - c*x ≤ f y - c*y := by
    let g (d : ℝ) := (1-d)*(f y - c*y) + d*b
    have hg : Continuous g := by unfold g; fun_prop
    have ht : ∀ᶠ d in 𝓝[>] (0:ℝ), f x - c*x ≤ g d := by
      filter_upwards [eventually_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
        with d hd hu
      change 0 < d at hd
      let z := y + (x-y)/d
      have he : (1-d)*y + d*z = x := by unfold z; field_simp; ring
      have hf := h.2 (Set.mem_univ y) (Set.mem_univ z) (sub_nonneg.mpr hu.le) hd.le
        (show (1-d)+d = 1 by ring)
      simp only [smul_eq_mul,he] at hf
      unfold g
      linarith only [hf,mul_le_mul_of_nonneg_left (hb z) hd.le,congrArg (fun s => c*s) he]
    simpa [g] using ge_of_tendsto (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ht
  linarith only [ha t 0,ha 0 t]

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (A : Placement κ ℂ)
    (v : InfinitePlace K) (X : Raw (Option κ) ℂ)
    (hX : X.val ≠ 0) {c : ℝ}
    (hc : Tendsto (U.hubLog ht hw A v X) atTop (𝓝 c)) (a : X.site none → ℝ)

local notation "L" => U.hubLog ht hw A v
local notation "V" => U.hubVolume ht hw A v

include hd hX hc in
theorem expRow_limit (z : ℂ) :
    Tendsto (L (X.expRow none a z)) atTop (𝓝 (V (X.expRow none a z))) := by
  classical
  let d := fun j => Complex.exp (↑(a j)*z)
  have hn : (Matrix.diagonal d).det ≠ 0 := by simp [d,Finset.prod_ne_zero_iff]
  have he := U.hubVolume_actRow_limit ht hw hd A v X (Matrix.diagonal d) hn hX hc
  rw [Raw.actRow_diagonal] at he
  exact he

include hd hX hc in
theorem convex_hubVolume :
    ConvexOn ℝ Set.univ (fun t : ℝ => V (X.expRow none a t)) := by
  refine ⟨convex_univ,fun x hx y hy t s ht' hs he => ?_⟩
  simp only [smul_eq_mul]
  have hv (t : ℝ) := U.expRow_limit ht hw hd A v X hX hc a (t:ℂ)
  refine le_of_tendsto_of_tendsto (hv _) (((hv x).const_mul t).add ((hv y).const_mul s))
    (Eventually.of_forall fun r => ?_)
  let f (z : ℝ) := Real.log (U.complexPrice ht hw (A.config r) v (X.expRow none a z))
  let b := (r+τ/2)*Real.log (Fintype.card (X.site none))
  have hu : ConvexOn ℝ Set.univ f := U.convex_expRow ht hw (A.config r) v X hX none a
  change f (t*x+s*y) - b ≤ t*(f x - b) + s*(f y - b)
  have hf := hu.2 hx hy ht' hs he
  simp only [smul_eq_mul] at hf
  linarith only [hf,congrArg (fun z => z*b) he]

end
end ZilberPink.Spectrum.Adelic.Evaluation
