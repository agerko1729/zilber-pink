import ZilberPink.MeridianLimitTransport
import ZilberPink.MeridianLimitCircle
import ZilberPink.FirstMonodromyActual
import ZilberPink.ZEClass

/-!
# The return of a logarithmic system on shrinking circles
-/

namespace ZilberPink.Fuchsian.MeridianLimit

open Set Filter Matrix Coordinates PlaneVariation Energy.Hermitian.EndCover
open unitInterval RiemannCover RiemannCover.Inertia PathCover Physical Infinitesimal BoundaryFamily DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {q : Pole P} {A B K : ℂ → Mat r}

def rescale (B : ℂ → Mat r) (s : ℂ × ℂ) := s.2⁻¹ • B (s.1*s.2)

def localResidue (A : ℂ → Mat r) (q : Pole P) (R : Mat r) : Prop :=
  ∃ B K : ℂ → Mat r, AnalyticAt ℂ B 0 ∧ B 0 = R ∧
    ∀ᶠ z in 𝓝[≠] (0:ℂ), (K z).det ≠ 0 ∧ Between (pull q.back A) (fun t => t⁻¹ • B t) K z

theorem scaled_between {s z : ℂ} (hs : s ≠ 0) (hz : z ≠ 0)
    (h : Between (pull q.back A) (fun t => t⁻¹ • B t) K (s*z)) :
    Between (pull (fun t => q.back (s*t)) A) (fun t => rescale B (s,t)) (fun t => K (s*t)) z := by
  have he : HasDerivAt (fun t => s*t) s z := by simpa using (hasDerivAt_id z).const_mul s
  have ht := (q.analytic_back (mul_ne_zero hs hz)).differentiableAt.hasDerivAt.comp z he
  have hd : deriv (fun t => q.back (s*t)) z = deriv q.back (s*z) * s := ht.deriv
  apply (h.scomp z he).congr_deriv
  simp only [pull,rescale,hd,smul_sub,smul_mul_assoc,mul_smul_comm,smul_smul,
    show s * (s*z)⁻¹ = z⁻¹ by field_simp,mul_comm s (deriv q.back _)]

variable {f : Mat r → ℂ} (h : Invariant f) {x : punctured P} {g : Loops x} {L R : Mat r}

include h in
theorem Invariant.meridian (ha : AnalyticOnNhd ℂ A (punctured P)) (hd : L.det ≠ 0)
    (hg : Meridian (place q) g) (hr : localResidue A q R) :
    f (returnRep ha x hd g) = f (returnMatrix (fun z => z⁻¹ • R) (circle q) 1) := by
  obtain ⟨B,K,hb,he,hk⟩ := hr
  let U := framedReturn (rescale B) (circle q) (fun _ => 1)
  have hc : ContinuousAt (f ∘ U) 0 := by
    apply h.continuous.continuousAt.comp
    apply AnalyticAt.continuousAt (𝕜:=ℂ)
    refine analytic_framedReturn _ (fun t => ?_) analyticAt_const (by simp)
    have hn : (circle q t).val ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_circle];exact one_ne_zero)
    let x := ((0:ℂ),(circle q t).val)
    have hi : AnalyticAt ℂ (Prod.fst : ℂ × ℂ → ℂ) x := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
    have hj : AnalyticAt ℂ (Prod.snd : ℂ × ℂ → ℂ) x := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
    exact (hj.inv hn).fun_smul (hb.comp_of_eq (hi.fun_mul hj) (zero_mul _))
  have hu : U 0 = returnMatrix (fun z => z⁻¹ • R) (circle q) 1 := by simp only [U,framedReturn,rescale,zero_mul,he]
  rw [← hu]
  by_contra hn
  have hh := ((eventually_nhdsWithin_iff.mp hk).and hb.eventually_analyticAt).and (hc.eventually_ne (Ne.symm hn))
  obtain ⟨ε,hε,hU⟩ := Metric.mem_nhds_iff.mp hh
  obtain ⟨a,ha',hs⟩ := exists_circle_small q hε hg
  obtain ⟨y,η,δ,hδ,hη⟩ := PathCover.peripheralLoop_iff.mp ha'
  let s := q.u (Energy.Hermitian.around (center q) a 0)
  have hs' : s ≠ 0 := norm_pos_iff.mp hs.1
  have hu' := hU (mem_ball_zero_iff.mpr hs.2)
  apply hu'.2
  change f (U s) = f (returnRep ha x hd g)
  change g = FundamentalGroup.fromPath (.mk ((η.trans δ).trans η.symm)) at hη
  rw [hη,returnRep_loop,h.around ha hd]
  let v := fun z : ℂ => s*z
  have hv (z) : AnalyticAt ℂ v z := analyticAt_const.fun_mul analyticAt_id
  have hi (t : I) : v (circle q t).val ∈ Metric.ball 0 ε := by
    rw [mem_ball_zero_iff,show v _ = _ * _ from rfl,norm_mul,norm_circle,mul_one]
    exact hs.2
  have hj (t : I) : (circle q t).val ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_circle];exact one_ne_zero)
  refine h.change (circle q) δ (g:=q.back ∘ v) (K:=K ∘ v) ha ?_ ?_ ?_ ?_ ?_
  · exact fun t => (analyticAt_id.inv (hj t)).fun_smul ((hU (hi t)).1.2.comp (hv _))
  · exact fun t => (q.analytic_back (mul_ne_zero hs' (hj t))).comp (hv _)
  · exact fun t => (on_circle q a t).trans (hδ t).symm
  · intro t
    filter_upwards [(hv _).continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hi t)),eventually_ne_nhds (hj t)] with z hz hz'
    exact scaled_between hs' hz' ((hU hz).1.1 (mul_ne_zero hs' hz')).2
  simpa only [Function.comp_apply,v,start,mul_one] using (hu'.1.1 hs').1

end
end ZilberPink.Fuchsian.MeridianLimit
