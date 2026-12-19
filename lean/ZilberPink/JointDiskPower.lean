import ZilberPink.FiberImage

/-! # Descent of analytic equations under a cyclic power substitution -/

namespace ZilberPink.ComplexGerms

open Coordinates Weierstrass Filter Set Metric
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {d m : ℕ}
    {g : Vec d → ℂ × E} {A T : Set (ℂ × E)}

private theorem power_small (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 0) {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    ∀ᶠ x in 𝓝 0, ∀ t : ℂ, t^m = (g x).1 → t ∈ U := by
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp hU
  have hc : ∀ᶠ x in 𝓝 0, ‖(g x).1‖ < R^m :=
    hg.continuousAt.fst.norm.eventually_lt continuousAt_const (by simpa [h₀] using pow_pos hR m)
  filter_upwards [hc] with x hx t ht
  rw [← ht,norm_pow] at hx
  have hh : ‖t‖ < R := lt_of_not_ge fun he => hx.not_ge (pow_le_pow_left₀ hR.le he _)
  exact hb (by simpa using hh)

theorem ZerosAt.descend_power (hA : ZerosAt A 0) (hm : 0 < m)
    (h : ∀ᶠ v in 𝓝 (0:ℂ × E), v ∈ A ↔ (v.1^m,v.2) ∈ T)
    (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 0) : ZerosAt (g ⁻¹' T) 0 := by
  let S := {v : Vec d × ℂ | v.2^m = (g v.1).1 ∧ (v.2,(g v.1).2) ∈ A}
  have hb : BoundedNear S 0 := by
    refine ⟨closedBall 0 1,isCompact_closedBall _ _,?_⟩
    filter_upwards [power_small (m := m) hg h₀ (closedBall_mem_nhds 0 zero_lt_one)] with x hx t ht
    exact hx t ht.1
  have ha (w : ℂ) : ZerosAt S (0,w) := by
    have hc : AnalyticAt ℂ (fun v : Vec d × ℂ => g v.1) (0,w) := hg.comp_of_eq analyticAt_fst rfl
    let f := fun v : Vec d × ℂ => v.2^m - (g v.1).1
    have hf : AnalyticAt ℂ f (0,w) := (analyticAt_snd.pow m).sub (analyticAt_fst.comp hc)
    by_cases hw : w = 0
    · subst w
      have hh : AnalyticAt ℂ (fun v : Vec d × ℂ => (v.2,(g v.1).2)) (0,0) :=
        analyticAt_snd.prod (analyticAt_snd.comp hc)
      refine ((ZerosAt.zero hf).inter (hA.preimage hh (by simp [h₀]))).congr ?_
      exact Eventually.of_forall fun _ => by simp only [S,f,mem_setOf_eq,mem_inter_iff,mem_preimage,sub_eq_zero]
    have hn : f (0,w) ≠ 0 := by simp [f,h₀,hw]
    refine ZerosAt.empty.congr ?_
    filter_upwards [hf.continuousAt.eventually_ne hn] with v hv
    exact iff_of_false (notMem_empty v) (fun ht => hv (sub_eq_zero.mpr ht.1))
  have hv (w : ℂ) : Vertical S 0 w := by
    apply vertical_of_equations (ha w)
    have hf : ∃ᶠ z in 𝓝 (0:ℂ), w+z ≠ 0 := by
      by_cases hw : w = 0
      · subst w
        simpa only [zero_add] using (eventually_mem_nhdsWithin (a := (0:ℂ)) (s := {0}ᶜ)).frequently.filter_mono nhdsWithin_le_nhds
      exact ((continuousAt_const.add continuousAt_id).eventually_ne (by simpa using hw)).frequently
    refine hf.mono fun z hz ht => ?_
    have hh : (w+z)^m = (g 0).1 := ht.1
    rw [h₀] at hh
    exact pow_ne_zero _ hz hh
  apply (image_zeros hb hv ha).congr
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp h
  have ht : Tendsto (fun y => (g y).2) (𝓝 0) (𝓝 0) := by simpa only [h₀,Prod.snd_zero] using hg.continuousAt.snd.tendsto
  filter_upwards [ht.eventually hV,power_small (m := m) hg h₀ hU] with x hx ht
  have he (w : ℂ) (hw : w^m = (g x).1) : (w,(g x).2) ∈ A ↔ g x ∈ T := by
    have hh := hUV (show (w,(g x).2) ∈ U ×ˢ V from ⟨ht w hw,hx⟩)
    change (w,(g x).2) ∈ A ↔ (w^m,(g x).2) ∈ T at hh
    rwa [hw,Prod.eta] at hh
  constructor
  · rintro ⟨w,hw,hv⟩
    exact (he _ hw).mp hv
  intro hT
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (g x).1 hm
  exact ⟨w,hw,(he _ hw).mpr hT⟩

end ZilberPink.ComplexGerms
