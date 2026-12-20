import ZilberPink.DiskFlowConst
import ZilberPink.MovingPicardSolution
import ZilberPink.LogDegreeGauge

/-! Analytic radial endpoints in a parameter and a space variable. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open DiskFlow Coordinates Filter Metric
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
variable {r : ℕ} {A : Z × ℂ → Mat r} {x : ℂ} {a : Z}

private def pathMatrix (A : Z × ℂ → Mat r) (x : ℂ) (i j : Fin r) (p : ℂ × (Z × ℂ)) :=
  (p.2.2-x)*A (p.2.1,x+p.1*(p.2.2-x)) i j

private def radialFrame (A : Z × ℂ → Mat r) (x : ℂ) (p : Z × ℂ) : Mat r :=
  fun i j => MovingPicard.endpoint (pathMatrix A x) (fun k => (1:Mat r) k j) p i

private theorem analytic_path {p : ℂ × (Z × ℂ)} (h : AnalyticAt ℂ A (p.2.1,x+p.1*(p.2.2-x))) (i j) :
    AnalyticAt ℂ (pathMatrix A x i j) p := by
  have hg : AnalyticAt ℂ (fun q : ℂ × (Z × ℂ) => q.2.2-x) p :=
    (analyticAt_snd.comp analyticAt_snd).sub analyticAt_const
  have hf : AnalyticAt ℂ (fun q : ℂ × (Z × ℂ) => (q.2.1,x+q.1*(q.2.2-x))) p :=
    (analyticAt_fst.comp analyticAt_snd).prod (analyticAt_const.add (analyticAt_fst.mul hg))
  exact hg.mul (((LogDegree.entry i j).analyticAt _).comp (h.comp_of_eq hf rfl))

private theorem analytic_F (ha : AnalyticAt ℂ A (a,x)) : AnalyticAt ℂ (radialFrame A x) (a,x) := by
  let M := pathMatrix A x
  have ht (i j : Fin r) (t : I) : AnalyticAt ℂ (M i j) (((t:ℝ):ℂ),(a,x)) :=
    analytic_path (by simpa only [sub_self,mul_zero,add_zero] using ha) i j
  have hu := MovingPicard.small M (a,x) ht (R:=0) le_rfl (by simp) (by simp [M,pathMatrix])
  let L : (Fin r → Vec r) →L[ℂ] Mat r := LinearMap.toContinuousLinearMap
    { toFun := fun u i j => u j i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let G := fun p j => MovingPicard.endpoint M (fun k => (1:Mat r) k j) p
  have hg : AnalyticAt ℂ G (a,x) := analyticAt_pi_iff.mpr fun j => MovingPicard.analytic_endpoint _ _ _ ht hu
  exact (L.analyticAt _).comp hg

theorem exists_radial (ha : AnalyticAt ℂ A (a,x)) :
    ∃ U : Z × ℂ → Mat r, AnalyticAt ℂ U (a,x) ∧
      ∀ᶠ p in 𝓝 (a,x), ∀ W : ℂ → Mat r, W x = 1 →
        (∀ t : I, let y := x+((t:ℝ):ℂ)*(p.2-x); HasDerivAt W (A (p.1,y) * W y) y) →
        U p = W p.2 := by
  refine ⟨radialFrame A x,analytic_F ha,?_⟩
  let M := pathMatrix A x
  let b : ℝ := 1/((r:ℝ)+1)
  have hb : 0 < b := by unfold b;positivity
  have hr : (r:ℝ)*b < 1 := by
    rw [show (r:ℝ)*b = (r:ℝ)/((r:ℝ)+1) by simp [b,div_eq_mul_inv]]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  have hh : ∀ᶠ p in 𝓝 (a,x), ∀ i j : Fin r, ∀ t : I,
      AnalyticAt ℂ (M i j) (((t:ℝ):ℂ),p) ∧ ‖M i j (((t:ℝ):ℂ),p)‖ ≤ b := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h (t : I) : ∀ᶠ q in 𝓝 ((a,x),t), AnalyticAt ℂ (M i j) (((q.2:ℝ):ℂ),q.1) ∧
        ‖M i j (((q.2:ℝ):ℂ),q.1)‖ ≤ b := by
      have ht : AnalyticAt ℂ (M i j) (((t:ℝ):ℂ),(a,x)) := analytic_path (by simpa using ha) i j
      have he : ‖M i j (((t:ℝ):ℂ),(a,x))‖ < b := by simpa [M,pathMatrix] using hb
      have hc : ContinuousAt (fun q : (Z × ℂ) × I => (((q.2:ℝ):ℂ),q.1)) ((a,x),t) := by fun_prop
      exact hc.eventually (ht.eventually_analyticAt.and ((ht.continuousAt.norm.eventually_lt_const he).mono fun _ h => h.le))
    simpa only [Set.mem_univ,forall_true_left] using isCompact_univ.eventually_forall_of_forall_eventually fun t _ => h t
  filter_upwards [hh] with p hp W h₀ hW
  have hk := MovingPicard.small M p (fun i j t => (hp i j t).1) hb.le hr (fun i j t => (hp i j t).2)
  let γ := fun t : ℝ => x+(t:ℂ)*(p.2-x)
  have hg (t : ℝ) : HasDerivAt γ (p.2-x) t := by
    have ht := ((hasDerivAt_id t).smul_const (p.2-x)).const_add x
    simpa only [γ,id_eq,one_smul,Complex.real_smul] using ht
  ext i j
  let f := fun t : ℝ => fun k => W (γ t) k j
  have hf : f 0 = fun k => (1:Mat r) k j := by simp [f,γ,h₀]
  have hd (k : Fin r) (t : I) : HasDerivAt (fun s => f s k)
      (∑ l, M k l (((t:ℝ):ℂ),p) * f t l) (t:ℝ) := by
    have he := (LogDegree.entry k j).hasFDerivAt.comp_hasDerivAt _ (hW t)
    have hv := (he.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (t:ℝ) (hg t) rfl
    change HasDerivAt (fun s => f s k) ((p.2-x)*((A (p.1,γ t) * W (γ t)) k j)) (t:ℝ) at hv
    simpa only [Matrix.mul_apply,Finset.mul_sum,M,pathMatrix,f,γ,mul_assoc] using hv
  have he := congrFun (MovingPicard.endpoint_eq M _ p (fun i j t => (hp i j t).1) hk hf hd) i
  simpa [radialFrame,f,γ,M] using he

end
end ZilberPink.Fuchsian.Infinitesimal
