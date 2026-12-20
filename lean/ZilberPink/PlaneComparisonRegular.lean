import ZilberPink.PlaneComparisonSpectrum
import ZilberPink.DiskFlowConst

/-!
# No comparison pole between normalized logarithmic residues

Multiplying a meromorphic comparison by a power of the
parameter gives a holomorphic matrix. If the power is
positive, the differential equation forces its value at
the center to vanish. Division reduces the power by one.
-/

namespace ZilberPink.Coordinates.LogDegree

open Matrix Filter Fuchsian.DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {A B F H : ℂ → Mat r} {p : ℂ}

def NormalAt (A : ℂ → Mat r) (p : ℂ) :=
  ∃ U : ℂ → Mat r, AnalyticAt ℂ U p ∧ UnitSpectrum (U p) ∧ ∀ᶠ t in 𝓝[≠] p, (t-p) • A t = U t

private theorem derivative_power (n : ℕ) {t : ℂ} (ht : Between A B F t)
    (hH : H =ᶠ[𝓝 t] (fun z => (z-p)^(n+1) • F z)) :
    (t-p) • deriv H t = ((n+1:ℕ):ℂ) • H t + ((t-p) • B t)*H t - H t*((t-p) • A t) := by
  have he := ((((hasDerivAt_id t).sub_const p).fun_pow (n+1)).fun_smul ht).congr_of_eventuallyEq hH
  have he' : deriv H t = (id t-p)^(n+1) • (B t*F t-F t*A t) +
      ((n+1:ℕ)*(id t-p)^(n+1-1)*1) • F t := he.deriv
  rw [he',hH.self_of_nhds]
  simp only [Nat.add_sub_cancel,id_eq,mul_one,smul_add,smul_sub,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [show (t-p)*((n+1:ℕ)*(t-p)^n) = (n+1:ℕ)*(t-p)^(n+1) by rw [pow_succ]; ring,
    mul_comm ((t-p)^(n+1)) (t-p)]
  abel

theorem removable_horizontal (hA : NormalAt A p) (hB : NormalAt B p)
    (hf : ∀ᶠ t in 𝓝[≠] p, Between A B F t) (hm : MeromorphicAt F p) :
    ∃ H : ℂ → Mat r, AnalyticAt ℂ H p ∧ H =ᶠ[𝓝[≠] p] F := by
  obtain ⟨U,hu,hU,he⟩ := hA
  obtain ⟨W,hw,hW,hk⟩ := hB
  have hr (n : ℕ) (G : ℂ → Mat r) (hg : AnalyticAt ℂ G p)
      (hc : G =ᶠ[𝓝[≠] p] fun t => (t-p)^n • F t) :
      ∃ H : ℂ → Mat r, AnalyticAt ℂ H p ∧ H =ᶠ[𝓝[≠] p] F := by
    induction n generalizing G with
    | zero => exact ⟨G,hg,by simpa only [pow_zero,one_smul] using hc⟩
    | succ n ih =>
      have hd : AnalyticAt ℂ (fun t => (t-p) • deriv G t) p :=
        (analyticAt_id.sub analyticAt_const).fun_smul hg.deriv
      have hb : AnalyticAt ℂ (fun t => ((n+1:ℕ):ℂ) • G t + W t*G t - G t*U t) p :=
        ((analyticAt_const.fun_smul hg).add (hw.fun_mul hg)).sub (hg.fun_mul hu)
      have h : ∀ᶠ t in 𝓝 p, (t-p) • deriv G t = ((n+1:ℕ):ℂ) • G t + W t*G t - G t*U t := by
        apply (hd.frequently_eq_iff_eventually_eq hb).mp
        apply Eventually.frequently
        have he' := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hc)
        filter_upwards [he,hk,hf,he'.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h₁ h₂ h₃ h₄ hn
        rw [← h₁,← h₂]
        apply derivative_power n h₃
        exact (h₄.and (eventually_ne_nhds (show t ≠ p from hn))).mono fun _ hh => hh.1 hh.2
      have hz : G p = 0 := by
        apply hU.intertwiner hW (Nat.succ_pos n)
        simpa only [sub_self,zero_smul] using h.self_of_nhds.symm
      obtain ⟨b,hb'⟩ := hg
      refine ih (dslope G p) ⟨_,hb'.has_fpower_series_dslope_fslope⟩ ?_
      filter_upwards [hc,self_mem_nhdsWithin] with t ht hn
      apply (smul_right_inj (sub_ne_zero.mpr (show t ≠ p from hn))).mp
      rw [sub_smul_dslope,hz,sub_zero,ht,pow_succ',smul_smul]
  obtain ⟨n,hn⟩ := hm
  exact hr n _ hn (Eventually.of_forall fun _ => rfl)

end
end ZilberPink.Coordinates.LogDegree
