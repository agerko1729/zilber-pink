import ZilberPink.ACHDisk
import ZilberPink.ACBDescent
import ZilberPink.ComplexRational

/-!
# Logarithmic data along an approach parametrized by a disk
-/

namespace ZilberPink.Coordinates

open Filter Matrix NormedSpace HodgeMinors Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {p : ℂ} {r : ℝ} {m : ℕ}

theorem exists_disk_parameter (hr : 0 < r) (hm : 0 < m) :
    ∃ s : ℂ → ℂ, Tendsto s (𝓝[≠] p) (𝓝[≠] 0) ∧ ∀ t, powerDisk p r m (s t) = t := by
  let c := (r:ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero
  choose s hs using fun t : ℂ => IsAlgClosed.exists_pow_nat_eq ((t-p)/c) hm
  have hh (t) : powerDisk p r m (s t) = t := by
    change p + c * s t ^ m = _
    rw [hs,mul_div_cancel₀ _ hc,add_sub_cancel]
  refine ⟨s,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩,hh⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have he := mul_pos (norm_pos_iff.mpr hc) (pow_pos hε m)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds p he)] with t ht
    rw [dist_zero_right]
    have he' := congrArg norm (hs t)
    rw [norm_pow,norm_div] at he'
    by_contra! hv
    have hl : ε^m * ‖c‖ ≤ ‖t-p‖ := (le_div_iff₀ (norm_pos_iff.mpr hc)).mp
      ((pow_le_pow_left₀ hε.le hv m).trans_eq he')
    rw [Metric.mem_ball,dist_eq_norm,mul_comm] at ht
    exact ht.not_ge hl
  filter_upwards [self_mem_nhdsWithin] with t ht hz
  exact ht ((hh t).symm.trans (by rw [show s t = 0 from hz,powerDisk_zero hm]))

namespace Variation.LogDisk

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {V : Variation M d}
    {f : ℂ → X} {x : X} {T : RationalChange d} (D : V.LogDisk p r f x T)

theorem rational_entries (i j : Fin d) : ∃ q : ℚ, (q:ℂ) = D.N i j :=
  rational_of_fixed fun σ => congrArg (fun A : Mat d => A i j) (D.rational σ)

def frame (t z : ℂ) := phase D.N z * D.A t

theorem polynomial_frame : LogPolynomial.Frame D.frame :=
  (LogPolynomial.Frame.exp_nilpotent D.nilp).mul (LogPolynomial.Frame.analytic fun i j =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp D.analytic i) j)

variable {l : Filter X} {s : X → ℂ}

theorem of_parameter (hs : Tendsto s l (𝓝[≠] 0)) (he : ∀ᶠ y in l, f (powerDisk p r D.m (s y)) = y) :
    ∃ B : V.LogFrameAt l, B.Q = V.Q x ∧ B.t = s ∧ B.L = logCoord ∘ s ∧ B.F = D.frame ∧ B.PolynomialWeil := by
  have h := hs.eventually D.marked
  have h' : ∀ᶠ y in l, (D.frame (s y) (logCoord (s y))).det ≠ 0 ∧
      ∃ e ∈ integralFlagTransports V.label (V.Q y) (V.Q x) (V.H y y) (D.frame (s y) (logCoord (s y))),
        ∀ i, (weilForm V.weight V.label (V.Q x) (e.l * V.H y y) i i).re ≤ D.C * (1+‖logCoord (s y)‖)^D.b := by
    filter_upwards [h,he] with y hy he
    obtain ⟨hd,γ,hγ,hb⟩ := hy
    generalize V.transportChange γ = e at hγ hb
    rw [he] at hγ hb
    refine ⟨?_,e,hγ,fun i => (hb i).trans ?_⟩
    · rw [frame,det_mul]
      exact mul_ne_zero (phase_det _ _) hd
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _) D.nonneg
  let B : V.LogFrameAt l := ⟨V.Q x,s,logCoord ∘ s,logCoord_growth (hs.mono_right nhdsWithin_le_nhds)
    (hs.eventually self_mem_nhdsWithin),D.frame,D.polynomial_frame,h'.mono fun _ hy =>
      ⟨hy.1,hy.2.choose,hy.2.choose_spec.1⟩⟩
  exact ⟨B,rfl,rfl,rfl,rfl,D.C,D.b,h'.mono fun _ hy => hy.2⟩

theorem of_approach (hr : 0 < r) (hs : Tendsto s l (𝓝[≠] p)) (he : ∀ᶠ y in l, f (s y) = y) :
    ∃ B : V.LogFrameAt l, B.Q = V.Q x ∧ B.L = logCoord ∘ B.t ∧ B.F = D.frame ∧ B.PolynomialWeil := by
  obtain ⟨z,hz,he'⟩ := exists_disk_parameter (p := p) hr D.pos
  have hu : ∀ᶠ y in l, f (powerDisk p r D.m ((z ∘ s) y)) = y := by
    simpa only [Function.comp_apply,he'] using he
  obtain ⟨B,hB,ht,hL,hF,hW⟩ := D.of_parameter (hz.comp hs) hu
  exact ⟨B,hB,ht.symm ▸ hL,hF,hW⟩

end Variation.LogDisk
end
end ZilberPink.Coordinates
