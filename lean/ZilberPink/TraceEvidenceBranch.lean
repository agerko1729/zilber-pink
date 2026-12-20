import ZilberPink.SpinJetIdentities
import ZilberPink.LegendreSimpleBranch

/-!
# Arithmetic velocities of unramified algebraic germs

The particular polynomial used to present a germ can be singular at
the center. Finite jets remove the apparent pole in its velocity.
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

open MvPolynomial SpinSquare

def AlgebraicGerm (f : ℂ → ℂ) (x : ℂ) : Prop :=
  AnalyticAt ℂ f x ∧ ∃ p : MvPolynomial (Fin 2) ℂ, p ≠ 0 ∧ ∀ᶠ t in 𝓝 x, eval ![t,f t] p = 0

def raw (δ : ArithmeticDerivation) (f : ℂ → ℂ) (t : ℂ) := δ (f t) - δ t * deriv f t

namespace AlgebraicGerm
variable {x : ℂ} {f : ℂ → ℂ}

theorem simple (h : AlgebraicGerm f x) :
    ∃ p : MvPolynomial (Fin 2) ℂ, (∀ᶠ t in 𝓝 x, eval ![t,f t] p = 0) ∧
      ∃ᶠ t in 𝓝 x, eval ![t,f t] (pderiv 1 p) ≠ 0 := by
  obtain ⟨_,p,hp,he⟩ := h
  have ht : Tendsto (fun t : ℂ => x+t) (𝓝 0) (𝓝 x) := by
    simpa using (show ContinuousAt (fun t : ℂ => x+t) 0 by fun_prop).tendsto
  obtain ⟨q,hq,hq'⟩ := Legendre.PlaneGraph.frequently_simple hp (ht.eventually he)
  have hr : Tendsto (fun t : ℂ => t-x) (𝓝 x) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℂ => t-x) x by fun_prop).tendsto
  refine ⟨q,?_,fun hh => hq' (ht.eventually hh)⟩
  filter_upwards [hr.eventually hq] with t hu
  simpa only [add_sub_cancel] using hu

theorem drift (h : AlgebraicGerm f x) (δ : ArithmeticDerivation) (n : ℕ) :
    Drift δ n x f (raw δ f) := by
  obtain ⟨p,he,hn⟩ := h.simple
  obtain ⟨q,hq⟩ := Drift.exists_plane δ p
  let a := fun t => eval ![t,f t] q
  let b := fun t => eval ![t,f t] (pderiv 1 p)
  have hb := analytic_eval_branch h.1 (pderiv 1 p)
  have hu : ∀ᶠ t in 𝓝 x, a t + b t * raw δ f t = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr he,h.1.eventually_analyticAt] with t ht hf
    obtain ⟨v,hv⟩ := Drift.exists_truncation δ 1 hf
    have hg := ((hq hv).congr ht .rfl).value
    rw [show raw δ f t = v t from (sub_eq_iff_eq_add.mpr hv.value)]
    simpa [a,b] using hg.symm
  have ho : analyticOrderAt b x ≠ ⊤ := fun hz => hn ((analyticOrderAt_eq_top.mp hz).mono fun _ h' he' => he' h')
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp ho
  obtain ⟨u,h₁,h₂,h₃⟩ := hb.analyticOrderAt_eq_natCast.mp hm.symm
  obtain ⟨g,hg⟩ := Drift.exists_truncation δ (m+(n+1)) h.1
  have hq' : Drift δ (m+(n+1)) x (fun _ => 0) (fun t => a t + b t * g t) :=
    (hq hg).congr he .rfl
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hq'.right).mpr
    (show ∀ k < m+(n+1), iteratedDeriv k (fun t => a t + b t * g t) x = 0 from
      fun k hk => by simpa using (hq'.jet k hk).symm)
  obtain ⟨v,hv,hv'⟩ := (natCast_le_analyticOrderAt hq'.right).mp hz
  let R := fun t : ℂ => (t-x)^(n+1) * (v t / u t)
  have hR : AnalyticAt ℂ R x := ((analyticAt_id.sub analyticAt_const).pow _).mul (hv.div h₁ h₂)
  have h₀ : raw δ f x = g x :=
    sub_eq_iff_eq_add.mpr (hg.mono (k:=1) (by omega)).value
  have hh : raw δ f =ᶠ[𝓝 x] fun t => g t - R t := by
    filter_upwards [hu,h₃,hv',h₁.continuousAt.eventually_ne h₂] with t ht hu' he' hne
    by_cases ht' : t = x
    · simp [ht',R,h₀]
    change b t = (t-x)^m * u t at hu'
    change a t + b t * g t = (t-x)^(m+(n+1)) * v t at he'
    have hb' : b t ≠ 0 := hu' ▸ mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ht')) hne
    have hr : b t * R t = (t-x)^(m+(n+1)) * v t := by
      rw [hu',pow_add]
      dsimp only [R]
      field_simp
    apply mul_left_cancel₀ hb'
    linear_combination ht - he' + hr
  have hD : (n+1 : ℕ) ≤ analyticOrderAt R x :=
    (natCast_le_analyticOrderAt hR).mpr ⟨_,hv.div h₁ h₂,Eventually.of_forall fun _ => rfl⟩
  refine ⟨h.1,(hg.right.sub hR).congr hh.symm,fun k hk => ?_⟩
  rw [hh.iteratedDeriv_eq,iteratedDeriv_fun_sub hg.right.contDiffAt hR.contDiffAt,
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hR).mp hD k (by omega),sub_zero]
  exact hg.jet k (by omega)

end AlgebraicGerm
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
