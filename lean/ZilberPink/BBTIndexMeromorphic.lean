import ZilberPink.BBTIndexGrowth
import ZilberPink.BBTExistScalar

/-!
# Algebraicity of holomorphic functions controlled by a meromorphic scalar
-/

namespace ZilberPink
open Filter Set
open scoped Topology
noncomputable section

namespace RiemannCover
variable {f g : ℂ → ℂ}

theorem Grows.meromorphic (h : Grows g f) (hg : MeromorphicAt g 0)
    (hf : ∀ᶠ t in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ f t) : MeromorphicAt f 0 := by
  obtain ⟨C,k,_,hC⟩ := h
  obtain ⟨r,hr⟩ := hg
  simp only [sub_zero,smul_eq_mul] at hr
  let a := fun t : ℂ => t^(r*k+1) * f t
  let b := fun t : ℂ => ‖t‖ * (C * (‖t^r‖ + ‖t^r * g t‖)^k)
  have hb : ContinuousAt b 0 := continuousAt_id.norm.mul
    (continuousAt_const.mul (((continuousAt_id.pow _).norm.add hr.continuousAt.norm).pow _))
  have he (t : ℂ) : ‖a t‖ ≤ b t := by
    unfold a b
    rw [pow_succ,pow_mul,norm_mul,norm_mul,norm_pow,norm_mul]
    calc
      _ ≤ ‖t^r‖^k * ‖t‖ * (C * (1+‖g t‖)^k) :=
        mul_le_mul_of_nonneg_left (hC t) (by positivity)
      _ = _ := by rw [show ‖t^r‖ + ‖t^r‖ * ‖g t‖ = ‖t^r‖ * (1 + ‖g t‖) by ring,mul_pow]; ring
  have hc : ContinuousAt a 0 := by
    rw [ContinuousAt,show a 0 = 0 by simp [a],tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) he (by simpa [b] using hb.tendsto)
  have ha : AnalyticAt ℂ a 0 := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (hf.mono fun _ ht => ((analyticAt_id.pow _).mul ht).differentiableAt) hc
  exact ⟨r*k+1,by simpa [a] using ha⟩

end RiemannCover

namespace Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {f g : X → ℂ}

theorem regular_of_analytic_growth (hs : M.Smooth) (hf : ∀ x, M.GermAnalytic f x)
    (hg : M.MeromorphicEnds g) (hb : RiemannCover.Grows g f) :
    M.RegularInCharts (AffineLine.model ∅) (fun x => AffineLine.of (f x) (by simp)) := by
  apply regular_of_analytic_graph hs hf
  apply isClosed_scalarGraph hf
  intro u hu hm
  apply (hb.pull u).meromorphic (hg u hu hm)
  filter_upwards [eventually_mem_unitDisk] with t ht
  obtain ⟨j,hj,k,hk,he⟩ := hf (u t)
  apply (hk.comp_of_eq ((hu t ht).analytic_chart hj) rfl).congr
  have h := (M.eventually_point_iff (u t) (fun x => f (M.value x) = k (M.chart j (M.value x)))).mpr he
  exact ((hu t ht).continuousAt.eventually h).mono fun _ h' => h'.symm

end Coordinates.ProjectiveModel
end
end ZilberPink
