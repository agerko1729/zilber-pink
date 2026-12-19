import Mathlib.NumberTheory.ModularForms.LevelOne.Basic

/-!
# Level-one modular functions with finite limit at infinity
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace CM

open UpperHalfPlane MatrixGroups SlashInvariantForm ModularForm

def cusp : Filter ℂ := comap Complex.im atTop

instance : cusp.NeBot := by
  refine comap_neBot_iff_frequently.mpr (Eventually.frequently ?_)
  exact .of_forall fun t => ⟨Complex.I * t,by simp⟩

theorem im_cusp : Tendsto Complex.im cusp atTop := tendsto_comap

theorem cusp_pos : ∀ᶠ z in cusp, 0 < z.im := im_cusp.eventually (eventually_gt_atTop 0)

structure Modular (f : ℂ → ℂ) : Prop where
  analytic : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ f z
  inv : ∀ z : ℂ, 0 < z.im → f (-1/z) = f z
  shift : ∀ z : ℂ, 0 < z.im → f (z+1) = f z

variable {f : ℂ → ℂ}

theorem Modular.slash (h : Modular f) (A : SL(2,ℤ)) :
    (fun z : ℍ => f z) ∣[(0 : ℤ)] A = fun z : ℍ => f z := by
  apply slash_action_generators_SL2Z
  · ext z
    rw [SL_slash_apply,modular_S_smul]
    simpa [neg_div] using h.inv z z.im_pos
  · ext z
    rw [SL_slash_apply,modular_T_smul]
    simpa [add_comm] using h.shift z z.im_pos

theorem Modular.action (h : Modular f) (A : SL(2,ℤ)) (z : ℍ) : f (↑(A • z)) = f z := by
  simpa [SL_slash_apply] using congrFun (h.slash A) z

theorem Modular.constant (h : Modular f) {c : ℂ} (ht : Tendsto f cusp (𝓝 c)) :
    ∀ z : ℂ, 0 < z.im → f z = c := by
  have hu : Tendsto (fun z : ℍ => (z : ℂ)) atImInfty cusp := tendsto_comap_iff.mpr tendsto_comap
  have hb : IsBoundedAtImInfty (fun z : ℍ => f z) := by
    have he := ((ht.comp hu).norm.eventually (gt_mem_nhds (lt_add_one ‖c‖)))
    obtain ⟨A,hA⟩ := (atImInfty_mem _).mp he
    exact isBoundedAtImInfty_iff.mpr ⟨_,A,fun z hz => (hA z hz).le⟩
  let F : ModularForm 𝒮ℒ 0 := {
    toFun := fun z => f z
    slash_action_eq' A hA := by obtain ⟨B,rfl⟩ := hA; exact h.slash B
    holo' := by
      rw [mdifferentiable_iff]
      refine .congr (fun z hz => (h.analytic z hz).differentiableAt.differentiableWithinAt) fun z hz => ?_
      simp [ofComplex_apply_of_im_pos hz]
    bdd_at_cusps' hc := by
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
      intro A _
      rw [h.slash]
      exact hb }
  obtain ⟨b,he⟩ := ModularFormClass.levelOne_weight_zero_const F
  have ha (z : ℂ) (hz : 0 < z.im) : f z = b := congrFun he ⟨z,hz⟩
  have hh : Tendsto f cusp (𝓝 b) := tendsto_const_nhds.congr' (cusp_pos.mono fun z hz => (ha z hz).symm)
  exact fun z hz => (ha z hz).trans (tendsto_nhds_unique hh ht)

end CM
end
end ZilberPink.Legendre
