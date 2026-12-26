import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import ZilberPink.Spectrum.Homogeneity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Quadratic upper tangents at admissible points

Maximize a Lipschitz function after subtracting a quadratic
penalty. The center and coefficient of the penalty can be
chosen to put the contact point in any given nonempty open
set. Homogeneity then controls the value of the linear part
at a prescribed nearby point.
-/

namespace ZilberPink.Spectrum
open Filter Metric
open scoped InnerProductSpace NNReal Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : E → ℝ} {B : ℝ≥0}

/-- Where the function is affine along a line, the linear part
of an upper tangent must agree with its slope. -/
private theorem slope_eq {V g a : E} {L c : ℝ}
    (h : ∀ z, W (V+z) ≤ W V + ⟪g,z⟫_ℝ + L * ‖z‖^2)
    (ha : ∀ t : ℝ, -1 < t → W (V+t • a) = W V + t*c) :
    ⟪g,a⟫_ℝ = c := by
  let d := ⟪g,a⟫_ℝ - c
  let q := L * ‖a‖^2
  let F := fun t : ℝ => d*t + q*t^2
  have hm : IsLocalMin F 0 := by
    filter_upwards [eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
    have hu := h (t • a)
    rw [ha t ht, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hu
    unfold F d q
    linarith only [hu]
  have hf : HasDerivAt F d 0 := by
    simpa [F] using ((hasDerivAt_id' (0:ℝ)).const_mul d).add (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul q)
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero hf)

variable [FiniteDimensional ℝ E]

/-- Quadratic penalization on a small closed ball. Outside the
ball the penalty dominates the Lipschitz growth. -/
private theorem contact_open (hl : LipschitzWith B W) {U : Set E}
    (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ V ∈ U, ∃ (g : E) (L : ℝ), 0 ≤ L ∧ ‖g‖ ≤ 2*B ∧
      ∀ z, W (V+z) ≤ W V + ⟪g,z⟫_ℝ + L * ‖z‖^2 := by
  obtain ⟨Y,hY⟩ := hu
  obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp ho Y hY
  let r := s/2
  have hr := half_pos hs
  let L := (B:ℝ)/r
  have hL : 0 ≤ L := div_nonneg B.coe_nonneg hr.le
  have hB : L*r = B := div_mul_cancel₀ _ hr.ne'
  let F := fun z => W z - L * ‖z-Y‖^2
  have hf : Continuous F := hl.continuous.sub (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  obtain ⟨V,hV,hmax⟩ := (isCompact_closedBall Y r).exists_isMaxOn
    ⟨Y,mem_closedBall_self hr.le⟩ hf.continuousOn
  have hm (z : E) : F z ≤ F V := by
    by_cases hz : z ∈ closedBall Y r
    · exact hmax hz
    rw [mem_closedBall,dist_eq_norm] at hz
    have hz' := (lt_of_not_ge hz).le
    have hb : (B:ℝ) ≤ L*‖z-Y‖ := hB ▸ mul_le_mul_of_nonneg_left hz' hL
    have hw := hl.dist_le_mul z Y
    rw [Real.dist_eq,dist_eq_norm] at hw
    refine le_trans ?_ (hmax (mem_closedBall_self hr.le))
    simp only [F,sub_self,norm_zero]
    linarith only [(abs_le.mp hw).2, mul_le_mul_of_nonneg_right hb (norm_nonneg (z-Y))]
  let g := (2*L) • (V-Y)
  have hv : ‖V-Y‖ ≤ r := by simpa [mem_closedBall,dist_eq_norm] using hV
  refine ⟨V,hsub (closedBall_subset_ball (half_lt_self hs) hV),g,L,hL,?_,?_⟩
  · rw [show g = (2*L) • (V-Y) from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hv hL,hB]
  intro z
  have h := hm (V+z)
  unfold F at h
  rw [show V+z-Y = (V-Y)+z by abel, norm_add_sq_real] at h
  rw [show g = (2*L) • (V-Y) from rfl,real_inner_smul_left]
  linarith only [h]

/-- Near any prescribed value one can find an upper tangent
based in a dense open set. Its linear part agrees with the
function on the radial direction and kills invariant directions.
The function need not be differentiable at the contact point. -/
theorem upper_tangent (hl : LipschitzWith B W)
    (hh : ∀ (t : ℝ), 0 ≤ t → ∀ x, W (t • x) = t * W x)
    {U : Set E} (ho : IsOpen U) (hd : Dense U) (X : E) {ε : ℝ} (he : 0 < ε) :
    ∃ V ∈ U, ∃ (g : E) (L : ℝ), 0 ≤ L ∧
      (∀ h, W (V+h) ≤ W V + ⟪g,h⟫_ℝ + L * ‖h‖^2) ∧
      ⟪g,V⟫_ℝ = W V ∧ W X - ε ≤ ⟪g,X⟫_ℝ ∧
      ∀ a, (∀ t : ℝ, W (V+t • a) = W V) → ⟪g,a⟫_ℝ = 0 := by
  let r := ε/(3*B+1)
  have hr : 0 < r := by unfold r; positivity
  have hus : (U ∩ ball X r).Nonempty := hd.exists_mem_open isOpen_ball ⟨X,mem_ball_self hr⟩
  obtain ⟨V,⟨hV,hnear⟩,g,L,hL,hg,h⟩ := contact_open hl (ho.inter isOpen_ball) hus
  have hrad : ⟪g,V⟫_ℝ = W V := by
    refine slope_eq h fun t ht => ?_
    rw [show V + t • V = (1+t) • V by rw [add_smul,one_smul], hh _ (by linarith only [ht])]
    ring
  refine ⟨V,hV,g,L,hL,h,hrad,?_,?_⟩
  · have hu := hl.dist_le_mul V X
    rw [Real.dist_eq,dist_eq_norm] at hu
    have hv := (real_inner_le_norm g (V-X)).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
    rw [inner_sub_right,hrad] at hv
    have hd' : ‖V-X‖ < ε/(3*B+1) := by simpa [mem_ball,dist_eq_norm,r] using hnear
    linarith only [(abs_le.mp hu).1, hv, (lt_div_iff₀ (by positivity)).mp hd', norm_nonneg (V-X)]
  intro a ha
  exact slope_eq h (fun t _ => by rw [ha,mul_zero,add_zero])

end
end ZilberPink.Spectrum

/-!
## Upper tangents of configuration widths

View the positions as a real inner product space of complex
coordinates. The size-two label gives a uniform Lipschitz bound.
Simultaneous translation invariance forces the sum of the
coordinates of the tangent vector to vanish.
-/

namespace ZilberPink.Spectrum.SpectralFamily
open Tensor
open scoped InnerProductSpace NNReal
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {K : Type*} [Field K] [NumberField K] {m : OrderKind} {W : Config ℂ → ℝ}
    (F : SpectralFamily K m W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)

include F hw hd

theorem width_lipschitz :
    LipschitzWith (Fintype.card ι) (fun V : EuclideanSpace ℂ ι => W (Config.of V.ofLp)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let A : Raw ι K := Raw.diagonal 2
  have ha (i) : Fintype.card (A.site i) = 2 := Fintype.card_fin 2
  have h := F.transport hw A x.ofLp y.ofLp
  change |W (Config.of x.ofLp) * Real.log (F.eval (Config.of x.ofLp) 2) -
    W (Config.of y.ofLp) * Real.log (F.eval (Config.of y.ofLp) 2)| ≤ _ at h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [map_ofNat, ← sub_mul, abs_mul, abs_of_pos hl, hd, ha, Nat.cast_ofNat,
    ← Finset.sum_mul] at h
  rw [Real.dist_eq]
  refine (le_of_mul_le_mul_right h hl).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => PiLp.dist_apply_le x y i)

theorem width_translate (C : Config ℂ) (a : ℂ) : W (C.move (· + a)) = W C := by
  have h := F.translate hw hd C 2 a
  simp only [prices, map_ofNat] at h
  exact mul_right_cancel₀ (Real.log_pos (by norm_num)).ne' h

/-- For either order, assuming homogeneity of the widths, choose
an admissible contact point. The linear part of the upper tangent has zero coordinate sum. -/
theorem width_tangent
    (hh : ∀ (t : ℝ), 0 ≤ t → ∀ C, W (C.move (t • ·)) = t * W C)
    {U : Set (EuclideanSpace ℂ ι)} (ho : IsOpen U) (hu : Dense U)
    (X : EuclideanSpace ℂ ι) {ε : ℝ} (he : 0 < ε) :
    ∃ V ∈ U, ∃ (g : EuclideanSpace ℂ ι) (L : ℝ), 0 ≤ L ∧
      (∀ h, W (Config.of (V+h).ofLp) ≤ W (Config.of V.ofLp) + ⟪g,h⟫_ℝ + L * ‖h‖^2) ∧
      ⟪g,V⟫_ℝ = W (Config.of V.ofLp) ∧ W (Config.of X.ofLp) - ε ≤ ⟪g,X⟫_ℝ ∧ ∑ i, g i = 0 := by
  obtain ⟨V,hV,g,L,hL,h,hr,ht,ha⟩ := upper_tangent (F.width_lipschitz hw hd)
    (fun t ht v => hh t ht (Config.of v.ofLp)) ho hu X he
  refine ⟨V,hV,g,L,hL,h,hr,ht,?_⟩
  let z := ∑ i, g i
  let a := WithLp.toLp 2 (fun _ : ι => z)
  have hz := ha a (fun t => F.width_translate hw hd (Config.of V.ofLp) (t • z))
  rw [PiLp.inner_apply] at hz
  change ∑ i, ⟪g i,z⟫_ℝ = 0 at hz
  rw [← sum_inner] at hz
  exact inner_self_eq_zero.mp hz

end
end ZilberPink.Spectrum.SpectralFamily

/-!
## Upper tangents at planar configurations

For any three distinct indices, noncollinearity is an open
dense condition. Perturb two positions by a real and a purely
imaginary increment. The signed area determinant varies
quadratically with a nonzero leading coefficient.
-/

namespace ZilberPink.Spectrum
open Metric
open scoped InnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def det2 (a b : ℂ) : ℝ := a.re*b.im - a.im*b.re

private def area (i j k : ι) (V : EuclideanSpace ℂ ι) : ℝ :=
  det2 (V j - V i) (V k - V i)

omit [DecidableEq ι] [Fintype ι] in
private theorem interior_of_area {V : EuclideanSpace ℂ ι} {i j k : ι}
    (h : area i j k V ≠ 0) : (interior (convexHull ℝ (Set.range V.ofLp))).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  let S := affineSpan ℝ (Set.range V.ofLp)
  have hs (l : ι) : V l ∈ S := subset_affineSpan _ _ (Set.mem_range_self _)
  let a := V j - V i
  let b := V k - V i
  have ha : a ∈ S.direction := AffineSubspace.vsub_mem_direction (hs j) (hs i)
  have hb : b ∈ S.direction := AffineSubspace.vsub_mem_direction (hs k) (hs i)
  have hall (x : ℂ) : x ∈ S.direction := by
    have he : det2 a b • x = det2 x b • a + det2 a x • b := by
      apply Complex.ext <;> simp [det2] <;> ring
    rw [← inv_smul_smul₀ (show det2 a b ≠ 0 from h) x, he]
    exact S.direction.smul_mem _ (S.direction.add_mem (S.direction.smul_mem _ ha) (S.direction.smul_mem _ hb))
  refine top_unique fun x _ => ?_
  exact (sub_add_cancel x (V i)) ▸ AffineSubspace.vadd_mem_of_mem_direction (hall (x - V i)) (hs i)

private theorem dense_area {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Dense {V : EuclideanSpace ℂ ι | area i j k V ≠ 0} := by
  rw [Metric.dense_iff]
  intro V r hr
  let w := WithLp.toLp 2 (fun l : ι => if l = j then 1 else if l = k then Complex.I else 0)
  let q (t : ℝ) := V + t • w
  have hc : Continuous q := by unfold q; fun_prop
  have h₀ : (0:ℝ) ∈ q ⁻¹' ball V r := by simpa [q] using hr
  obtain ⟨s,hs,hu⟩ := Metric.isOpen_iff.mp (isOpen_ball.preimage hc) 0 h₀
  have hb : s/2 ∈ ball (0:ℝ) s := by simpa [abs_of_pos hs] using half_lt_self hs
  have hd : -(s/2) ∈ ball (0:ℝ) s := by simpa using hb
  by_contra hbad
  have hz (z : EuclideanSpace ℂ ι) (hz : z ∈ ball V r) : area i j k z = 0 := by
    by_contra h
    exact hbad ⟨z,hz,h⟩
  have he (t : ℝ) : area i j k (q t) + area i j k (q (-t)) = 2*area i j k V + 2*t^2 := by
    simp [area,det2,q,w,hij,hik,hjk.symm]
    ring
  have h := he (s/2)
  rw [hz _ (hu hb), hz _ (hu hd), hz V (mem_ball_self hr)] at h
  linarith only [h, sq_pos_of_pos (half_pos hs)]

/-- At least three positions suffice to choose an open dense
set of configurations with full-dimensional convex hull. -/
theorem dense_open_spanning (hι : 3 ≤ Fintype.card ι) :
    ∃ U : Set (EuclideanSpace ℂ ι), IsOpen U ∧ Dense U ∧
      ∀ V ∈ U, (interior (convexHull ℝ (Set.range V.ofLp))).Nonempty := by
  let e : Fin 3 ↪ ι := (Fin.castLEEmb hι).trans (Fintype.equivFin ι).symm.toEmbedding
  have hc : Continuous (area (e 0) (e 1) (e 2)) := by unfold area det2; fun_prop
  refine ⟨{V | area (e 0) (e 1) (e 2) V ≠ 0}, isOpen_ne_fun hc continuous_const, ?_,
    fun _ h => interior_of_area h⟩
  exact dense_area (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))

namespace SpectralFamily
open Tensor
variable [Nontrivial ι] {K : Type*} [Field K] [NumberField K] {m : OrderKind} {W : Config ℂ → ℝ}

/-- With three or more legs the tangent can be based at a
configuration whose convex hull contains an open disk. -/
theorem width_tangent_full (F : SpectralFamily K m W)
    (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
    (hh : ∀ (t : ℝ), 0 ≤ t → ∀ C, W (C.move (t • ·)) = t * W C)
    (hι : 3 ≤ Fintype.card ι) (X : EuclideanSpace ℂ ι) {ε : ℝ} (he : 0 < ε) :
    ∃ V : EuclideanSpace ℂ ι, (interior (convexHull ℝ (Set.range V.ofLp))).Nonempty ∧
      ∃ (g : EuclideanSpace ℂ ι) (L : ℝ), 0 ≤ L ∧
        (∀ h, W (Config.of (V+h).ofLp) ≤ W (Config.of V.ofLp) + ⟪g,h⟫_ℝ + L * ‖h‖^2) ∧
        ⟪g,V⟫_ℝ = W (Config.of V.ofLp) ∧ W (Config.of X.ofLp) - ε ≤ ⟪g,X⟫_ℝ ∧ ∑ i, g i = 0 := by
  obtain ⟨U,ho,hu,hi⟩ := dense_open_spanning hι
  obtain ⟨V,hV,h⟩ := F.width_tangent hw hd hh ho hu X he
  exact ⟨V,hi V hV,h⟩

end SpectralFamily
end
end ZilberPink.Spectrum
