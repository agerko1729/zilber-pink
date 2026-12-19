import ZilberPink.MovingPicardSolution
import ZilberPink.Base
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Extending a compatible system from a single germ by radial integration

No integrability equation for the system is needed if the
germ is already a joint solution of all directional equations.
-/

namespace ZilberPink.MovingPicard

open Set Filter Metric
open scoped Topology unitInterval
noncomputable section

open Coordinates

variable {d m : ℕ} {R B : ℝ} {c : Vec d}
    {A : Fin m → Fin m → Vec d × Vec d → ℂ} {f : Vec d → Vec m}

def radial (c : Vec d) (p : ℂ × Vec d) := c + p.1 • (p.2 - c)

theorem analytic_radial (c : Vec d) (p : ℂ × Vec d) : AnalyticAt ℂ (radial c) p :=
  analyticAt_const.add (analyticAt_fst.smul (analyticAt_snd.sub analyticAt_const))

theorem mem_radial {z : Vec d} (hz : z ∈ ball c R) (t : I) : radial c (((t:ℝ):ℂ),z) ∈ ball c R := by
  rw [mem_ball,dist_eq_norm,radial,add_sub_cancel_left,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt (by simpa only [mem_ball,dist_eq_norm] using hz)

private theorem deriv_radial (z : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => radial c ((s:ℂ),z)) (z-c) t := by
  have h := ((hasDerivAt_id t).smul_const (z-c)).const_add c
  simpa only [radial,← RCLike.real_smul_eq_coe_smul (K := ℂ),id_eq,one_smul] using h

def SolvesAt (A : Fin m → Fin m → Vec d × Vec d → ℂ) (f : Vec d → Vec m) (x : Vec d) : Prop :=
  AnalyticAt ℂ f x ∧ ∀ v i, fderiv ℂ f x v i = ∑ j, A i j (x,v) * f x j

theorem exists_radial_extension (hr : 0 < R) (hb : 0 ≤ B) (hl : (m:ℝ)*B < 1)
    (ha : ∀ i j x, x ∈ ball c R → ∀ v, AnalyticAt ℂ (A i j) (x,v))
    (hs : ∀ i j x, x ∈ ball c R → ∀ v, ‖v‖ < R → ‖A i j (x,v)‖ ≤ B)
    (hf : ∀ᶠ y in 𝓝 c, SolvesAt A f y) :
    ∃ g : Vec d → Vec m, g =ᶠ[𝓝 c] f ∧ AnalyticOnNhd ℂ g (ball c R) := by
  let H := fun i j (p : ℂ × Vec d) => A i j (radial c p,p.2-c)
  have hh (z : Vec d) (hz : z ∈ ball c R) (i j : Fin m) (t : I) : AnalyticAt ℂ (H i j) (((t:ℝ):ℂ),z) := by
    let p := (((t:ℝ):ℂ),z)
    let q := fun u : ℂ × Vec d => (radial c u,u.2-c)
    have hq : AnalyticAt ℂ q p := (analytic_radial _ _).prod (analyticAt_snd.sub analyticAt_const)
    have hw : AnalyticAt ℂ (A i j) (q p) := ha i j _ (mem_radial hz t) _
    exact hw.comp hq
  have hunit (z : Vec d) (hz : z ∈ ball c R) : IsUnit (1 - operator m (coefficients H z)) :=
    small H z (hh z hz) hb hl fun i j t => hs i j _ (mem_radial hz t) (z-c)
      (by simpa only [mem_ball,dist_eq_norm] using hz)
  refine ⟨endpoint H (f c),?_,fun z hz => analytic_endpoint _ _ _ (hh z hz) (hunit z hz)⟩
  obtain ⟨r,hp,h⟩ := Metric.mem_nhds_iff.mp hf
  filter_upwards [ball_mem_nhds _ hr,ball_mem_nhds _ hp] with z hz hz'
  let g := fun t : ℝ => f (radial c ((t:ℂ),z))
  have h₀ : g 0 = f c := by simp [g,radial]
  have h₁ : g 1 = f z := by simp [g,radial]
  rw [← h₁]
  apply endpoint_eq H (f c) z (hh z hz) (hunit z hz) h₀
  intro i t
  obtain ⟨hA,hD⟩ := h (mem_radial hz' t)
  have hd := (hA.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (t:ℝ) (deriv_radial z t)
  let P : Vec m →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hh := P.hasFDerivAt.comp_hasDerivAt (t:ℝ) hd
  change HasDerivAt (fun s => g s i) (fderiv ℂ f (radial c (((t:ℝ):ℂ),z)) (z-c) i) (t:ℝ) at hh
  rw [hD] at hh
  exact hh

end
end ZilberPink.MovingPicard
