import ZilberPink.InfinitesimalGrowth

/-!
# Extensions of solutions with normalized endomorphism residue
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

def weight (p : ℂ) (n : ℕ) (F : ℂ → Mat r) (t : ℂ) := (t-p)^n • F t

theorem LocalEquation.weighted (h : LocalEquation p e U C F) (n : ℕ) :
    LocalEquation p (n+e) U (weight p n C) (weight p n F) := by
  filter_upwards [h] with t ht
  have hd : HasDerivAt (weight p n F)
      ((t-p)^n • deriv F t + ((n:ℂ)*(t-p)^(n-1)*1) • F t) t :=
    (((hasDerivAt_id t).sub_const p).fun_pow n).fun_smul ht.1.hasDerivAt
  refine ⟨hd.differentiableAt,?_⟩
  have hk : (t-p)*((n:ℂ)*(t-p)^(n-1)*1) = n*(t-p)^n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel,pow_succ]; ring
  have hd' : deriv (weight p n F) t = (t-p)^n • deriv F t + ((n:ℂ)*(t-p)^(n-1)*1) • F t := hd.deriv
  rw [hd',smul_add,smul_comm (t-p) ((t-p)^n),ht.2,smul_smul,hk]
  simp only [weight,Nat.cast_add,smul_add,smul_sub,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm ((t-p)^n) (e:ℂ),add_mul,add_smul]
  abel

theorem LocalEquation.center (h : LocalEquation p e U C F)
    (hu : AnalyticAt ℂ U p) (hc : AnalyticAt ℂ C p)
    {G : ℂ → Mat r} (hg : AnalyticAt ℂ G p) (hk : G =ᶠ[𝓝[≠] p] F) :
    (e:ℂ) • G p + U p * G p - G p * U p + C p = 0 := by
  have hd : AnalyticAt ℂ (fun t => (t-p) • deriv G t) p :=
    (analyticAt_id.sub analyticAt_const).fun_smul hg.deriv
  have hb : AnalyticAt ℂ (fun t => (e:ℂ) • G t + U t * G t - G t * U t + C t) p :=
    (((analyticAt_const.fun_smul hg).add (hu.fun_mul hg)).sub (hg.fun_mul hu)).add hc
  have he := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hk)
  have hf : ∀ᶠ t in 𝓝[≠] p, (t-p) • deriv G t = (e:ℂ) • G t + U t * G t - G t * U t + C t := by
    filter_upwards [h,he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht he hn
    have he' : G =ᶠ[𝓝 t] F := (he.and (eventually_ne_nhds (show t ≠ p from hn))).mono fun _ hh => hh.1 hh.2
    rw [show deriv G t = deriv F t from he'.deriv_eq,he'.self_of_nhds,ht.2]
  simpa only [sub_self,zero_smul] using ((hd.frequently_eq_iff_eventually_eq hb).mp hf.frequently).self_of_nhds.symm

theorem LocalEquation.removable (h : LocalEquation p e U C F)
    (hu : AnalyticAt ℂ U p) (hs : UnitSpectrum (U p)) (hc : AnalyticAt ℂ C p) :
    ∃ H, AnalyticAt ℂ H p ∧ H =ᶠ[𝓝[≠] p] F := by
  have hr (n : ℕ) (G : ℂ → Mat r) (hg : AnalyticAt ℂ G p)
      (hk : G =ᶠ[𝓝[≠] p] weight p n F) :
      ∃ H, AnalyticAt ℂ H p ∧ H =ᶠ[𝓝[≠] p] F := by
    induction n generalizing G with
    | zero => exact ⟨G,hg,hk.mono fun t ht => by simpa only [weight,pow_zero,one_smul] using ht⟩
    | succ n ih =>
      have ha : AnalyticAt ℂ (weight p (n+1) C) p :=
        ((analyticAt_id.sub analyticAt_const).pow _).fun_smul hc
      have he := (h.weighted (n+1)).center hu ha hg hk
      have hz : G p = 0 := by
        apply hs.intertwiner hs (show 0 < n+1+e by omega)
        simpa only [weight,sub_self,zero_pow (Nat.succ_ne_zero n),zero_smul,add_zero] using he
      obtain ⟨b,hb⟩ := hg
      refine ih (dslope G p) ⟨_,hb.has_fpower_series_dslope_fslope⟩ ?_
      filter_upwards [hk,self_mem_nhdsWithin] with t ht hn
      apply (smul_right_inj (sub_ne_zero.mpr (show t ≠ p from hn))).mp
      rw [sub_smul_dslope,hz,sub_zero,ht,weight,weight,pow_succ',smul_smul]
  obtain ⟨n,hn⟩ := h.meromorphic hu hc
  exact hr n _ hn (Eventually.of_forall fun _ => rfl)

end Infinitesimal
end
end ZilberPink.Fuchsian
