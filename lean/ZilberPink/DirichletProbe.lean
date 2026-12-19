import ZilberPink.DirichletTruncation

/-!
# Local variations through positive definite metrics

Conjugation by the identity plus a scalar bump times
a constant matrix gives enough test directions.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius ComplexOrder ContDiff

noncomputable section

variable {r : ℕ} {x t : ℂ} {H : ℂ → Mat r}

def probeMatrix (A : Mat r) (b : ℂ → ℝ) (p : Point) := 1 + p.1 • ((b p.2 : ℂ) • A)

def adj {E : Type*} (G : E → Mat r) (p : E) := (G p)ᴴ

def probe (H : ℂ → Mat r) (A : Mat r) (b : ℂ → ℝ) :=
  adj (probeMatrix A b) * (H ∘ Prod.snd) * probeMatrix A b

theorem Smooth.adj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → Mat r} {x : E} (hs : Smooth G x) : Smooth (adj G) x := by
  let L : Mat r →ₗ[ℝ] Mat r := {
    toFun := Matrix.conjTranspose
    map_add' := conjTranspose_add
    map_smul' := fun _ _ => by simp }
  exact hs.clm L.toContinuousLinearMap

theorem Smooth.lift_snd (hs : Smooth H x) : Smooth (H ∘ Prod.snd) (t,x) :=
  ((continuous_snd.continuousAt (x := (t,x))).tendsto.eventually hs).mono
    fun p hp => hp.comp p contDiffAt_snd

variable (A : Mat r) {b : ℂ → ℝ}

@[simp] theorem probeMatrix_zero (x : ℂ) : probeMatrix A b (0,x) = 1 := by simp [probeMatrix]
@[simp] theorem probe_zero (x : ℂ) : probe H A b (0,x) = H x := by simp [probe,adj]
theorem probe_of_zero (hb : b x = 0) (t : ℂ) : probe H A b (t,x) = H x := by
  simp [probe,adj,probeMatrix,hb]

theorem smooth_probeMatrix (hb : ContDiff ℝ ∞ b) : Smooth (probeMatrix A b) (t,x) := by
  have hg : ContDiff ℝ ∞ (probeMatrix A b) :=
    contDiff_const.add (contDiff_fst.smul ((Complex.ofRealCLM.contDiff.comp (hb.comp contDiff_snd)).smul contDiff_const))
  exact Eventually.of_forall fun _ => hg.contDiffAt

theorem MetricGerm.probe (h : MetricGerm H x) (hb : ContDiff ℝ ∞ b) : MetricGerm (probe H A b) (0,x) := by
  have hs := smooth_probeMatrix (t := (0:ℂ)) (x := x) A hb
  have hu : ∀ᶠ p in 𝓝 ((0:ℂ),x), IsUnit (probeMatrix A b p) := by
    have hz : IsUnit (probeMatrix A b (0,x)) := by rw [probeMatrix_zero]; exact isUnit_one
    exact hs.at.continuousAt (Units.isOpen.mem_nhds hz)
  refine MetricGerm.of_smooth ((hs.adj.mul h.smooth.lift_snd).mul hs) ?_
  filter_upwards [hu,(continuous_snd.continuousAt (x := ((0:ℂ),x))).tendsto.eventually h.positive] with p hp hh
  exact hh.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hp)

theorem W_probeMatrix (hb : ContDiff ℝ ∞ b) :
    W T (probeMatrix A b) (0,x) = (2 * (b x : ℂ)) • A ∧ W (bar T) (probeMatrix A b) (0,x) = 0 := by
  let B := (b x : ℂ) • A
  have hs := smooth_probeMatrix (t := (0:ℂ)) (x := x) A hb
  let L : ℂ →L[ℝ] Mat r := (ContinuousLinearMap.id ℝ ℂ).smulRight B
  have he : fderiv ℝ (fun s => probeMatrix A b (s,x)) 0 = L :=
    (L.hasFDerivAt.const_add 1).fderiv
  rw [T,bar_par,W_par hs,W_par hs]
  simp only [W,hol,bar,D,Pi.smul_apply,Pi.add_apply,neg_neg]
  let N := fderiv ℝ (fun s => probeMatrix A b (s,x)) 0
  change N 1 + Complex.I • N (-Complex.I) = _ ∧ N 1 + Complex.I • N Complex.I = 0
  rw [show N = L from he]
  change (1:ℂ) • B + Complex.I • ((-Complex.I) • B) = _ ∧
    (1:ℂ) • B + Complex.I • (Complex.I • B) = 0
  simp only [one_smul,smul_smul,smul_neg,Complex.I_mul_I,neg_neg,neg_smul,add_neg_cancel,and_true]
  unfold B
  module

theorem speed_probe (h : MetricGerm H x) (hb : ContDiff ℝ ∞ b) :
    speed (probe H A b) T (0,x) = (2 * (b x : ℂ)) • A := by
  have hs := smooth_probeMatrix (t := (0:ℂ)) (x := x) A hb
  have hh := h.smooth.lift_snd (t := (0:ℂ))
  obtain ⟨ha,hb'⟩ := W_probeMatrix (x := x) A hb
  have hc := W_adj (bar T) hs (G := adj (probeMatrix A b)) (Eventually.of_forall fun _ => rfl)
  rw [bar_bar,hb',conjTranspose_zero] at hc
  have hd : W T (H ∘ Prod.snd) (0,x) = 0 := by
    rw [T,W_par hh]
    exact W_const hol (H x)
  rw [speed,Pi.mul_apply,Pi.inv_apply,probe_zero,probe,W_mul _ (hs.adj.mul hh) hs,W_mul _ hs.adj hh,
    ← hc,hd,ha]
  simp only [Pi.mul_apply,Function.comp_apply,adj,probeMatrix_zero,conjTranspose_one,zero_mul,
    mul_zero,add_zero,zero_add,one_mul,← mul_assoc,nonsing_inv_mul _ h.unit]

end
end ZilberPink.Energy.Dirichlet
