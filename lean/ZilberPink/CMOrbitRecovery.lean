import ZilberPink.CMGenericSection
import ZilberPink.ConstantRankLeaves

/-!
# Recovering a full germ of flag matches

A period submersion parametrizes all nearby matches when given
an extra parameter in its source. If that parameter already
represents the supplied flag, the parametrization returns it
unchanged. The two central frames need only represent the same flag.
-/

namespace ZilberPink.Coordinates

open Filter Function Module ComplexGerms LowerGauge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {d k r : ℕ}

/-- Keep the vertical coordinate of the free parameter. -/
private theorem recover_section {g : Vec d → Vec k} (hg : AnalyticAt ℂ g 0)
    (h₀ : g 0 = 0) {s : Vec k → Vec d} (hs : AnalyticAt ℂ s 0) (hs₀ : s 0 = 0)
    (he : ∀ᶠ t in 𝓝 0, g (s t) = t) :
    ∃ H : Vec k × Vec d → Vec d, AnalyticAt ℂ H (0,0) ∧ H (0,0) = 0 ∧
      ∀ᶠ w in 𝓝 (0,0), g (H w) = w.1 ∧ (g w.2 = w.1 → H w = w.2) := by
  have hi : g ∘ s =ᶠ[𝓝 0] id := he
  have hf : (fderiv ℂ g 0).toLinearMap.range = ⊤ := by
    have hh := hi.fderiv_eq (𝕜:=ℂ)
    have hhg : DifferentiableAt ℂ g (s 0) := hs₀.symm ▸ hg.differentiableAt
    rw [fderiv_comp 0 hhg hs.differentiableAt,hs₀,fderiv_id] at hh
    exact LinearMap.range_eq_top.mpr fun v => ⟨fderiv ℂ s 0 v,DFunLike.congr_fun hh v⟩
  have hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ g t).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ g 0).toLinearMap.range := by
    rw [hf,finrank_top]
    exact Eventually.of_forall fun _ => Submodule.finrank_le _
  obtain ⟨P,K,L,U,_,hL,hl,hu,_,hU,_⟩ := ConstantRank.product_chart hg hr
  let J := fun w : Vec k × Vec d => (P w.1,K w.2)
  have hJ : AnalyticAt ℂ J (0,0) :=
    ((P.analyticAt _).comp analyticAt_fst).prod ((K.analyticAt _).comp analyticAt_snd)
  have hj₀ : J (0,0) = (P (g 0),K 0) := by rw [h₀]
  let H := L ∘ J
  have hH : AnalyticAt ℂ H (0,0) := hL.comp_of_eq hJ hj₀
  have hz : H (0,0) = 0 := (congrArg L hj₀).trans hl.self_of_nhds
  have hgt : ∀ᶠ t in 𝓝 0, U (P t) = t := by
    have ht : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [hs₀] using hs.continuousAt.tendsto
    filter_upwards [ht.eventually hU,he] with t h heq
    rwa [heq] at h
  have ht : Tendsto H (𝓝 (0,0)) (𝓝 0) := by simpa only [hz] using hH.continuousAt.tendsto
  have hj : Tendsto J (𝓝 (0,0)) (𝓝 (P (g 0),K 0)) := hj₀ ▸ hJ.continuousAt.tendsto
  refine ⟨H,hH,hz,?_⟩
  filter_upwards [ht.eventually hU,hj.eventually hu,continuousAt_fst.eventually hgt,
    continuousAt_snd.eventually hl] with w h₁ h₂ h₃ h₄
  have hh : P (g (H w)) = P w.1 := congrArg Prod.fst h₂
  refine ⟨h₁.symm.trans ((congrArg U hh).trans h₃),fun hw => ?_⟩
  change L (P w.1,K w.2) = _
  rw [←hw]
  exact h₄

variable {a : Fin r → ℤ} {B : Mat r} {G : Set (Mat r)} {F : Vec d → Mat r}

/-- Local parameters separate the flags of the orbit and the plot
admits an analytic section in these parameters. -/
private theorem orbit_parameters
    (hr : RegularAt (flagSlice a (orbitFrames a G B) (F 0)) 1 k) (hf : AnalyticAt ℂ F 0)
    (hs : ∀ᶠ t in 𝓝 0, F t ∈ orbitFrames a G B) (hk : k ≤ flagRank a F) :
    ∃ (u : Mat r → Vec k) (s : Vec k → Vec d), AnalyticAt ℂ u (F 0) ∧ u (F 0) = 0 ∧
      AnalyticAt ℂ s 0 ∧ s 0 = 0 ∧ (∀ᶠ t in 𝓝 0, u (F (s t)) = t) ∧
      ∀ᶠ w : Mat r × Mat r in 𝓝 (F 0,F 0), w.1 ∈ orbitFrames a G B → w.2 ∈ orbitFrames a G B →
        (u w.1 = u w.2 ↔ ∀ p, step a w.1 p = step a w.2 p) := by
  obtain ⟨q,hq,hq₀,hsec⟩ := exists_orbitFlags_section hr hf hs hk
  obtain ⟨ψ,b,hψ,hb,h₀,hj,hc⟩ := hr
  let C := F 0
  have hd : C.det ≠ 0 := hs.self_of_nhds.1
  let v := sliceCoordinates a C
  have hv : AnalyticAt ℂ v C := analytic_sliceCoordinates a hd
  have hv₀ : v C = 1 := sliceCoordinates_self a hd
  have hb₀ : b 1 = 0 := by rw [←h₀]; exact hj.self_of_nhds.2
  let u := b ∘ v
  have hu : AnalyticAt ℂ u C := hb.comp_of_eq hv hv₀
  have hu₀ : u C = 0 := by simp only [u,comp_apply,hv₀,hb₀]
  let M := fun t => C * ψ t
  have hM : AnalyticAt ℂ M 0 := by
    apply analyticAt_pi_iff.mpr
    intro i
    exact analyticAt_pi_iff.mpr (analytic_mul_frame (A:=fun _ => C) (fun _ _ => analyticAt_const)
      (fun j l => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hψ j) l) i)
  have hM₀ : M 0 = C := by simp only [M,h₀,mul_one]
  let s := q ∘ M
  have ha : AnalyticAt ℂ s 0 := hq.comp_of_eq hM hM₀
  have hz : s 0 = 0 := (congrArg q hM₀).trans hq₀
  have he := eventually_sliceCoordinates a hd
  refine ⟨u,s,hu,hu₀,ha,hz,?_,?_⟩
  · have ht : Tendsto M (𝓝 0) (𝓝 C) := hM₀ ▸ hM.continuousAt.tendsto
    have hlim : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [hz] using ha.continuousAt.tendsto
    filter_upwards [hj,ht.eventually hsec,hlim.eventually (hf.continuousAt.eventually he)] with t hp hq' h'
    have hh : v (F (s t)) = ψ t :=
      eq_of_lower_step_eq hd h'.1 hp.1.1 h'.2.1 hp.1.2.1
        (fun p => (h'.2.2 p).trans (hq' hp.1.2.2 p).symm)
    exact (congrArg b hh).trans hp.2
  have ht : Tendsto v (𝓝 C) (𝓝 1) := hv₀ ▸ hv.continuousAt.tendsto
  have hi : ∀ᶠ A in 𝓝 C, A ∈ orbitFrames a G B → ψ (u A) = v A := by
    filter_upwards [he,ht.eventually hc] with A h heq hm
    have hd' : (C * v A).det ≠ 0 := by rw [Matrix.det_mul];exact mul_ne_zero hd h.1
    exact heq ⟨h.1,h.2.1,mem_orbitFrames_of_step_eq hd' h.2.2 hm⟩
  filter_upwards [continuousAt_fst.eventually (he.and hi),continuousAt_snd.eventually (he.and hi)]
    with w h₁ h₂ hm hn
  constructor
  · intro h p
    have hh := (h₁.2 hm).symm.trans ((congrArg ψ h).trans (h₂.2 hn))
    exact (h₁.1.2.2 p).symm.trans ((congrArg (fun A => step a (C * A) p) hh).trans (h₂.1.2.2 p))
  intro h
  exact congrArg b (eq_of_lower_step_eq hd h₁.1.1 h₂.1.1 h₁.1.2.1 h₂.1.2.1
    (fun p => (h₁.1.2.2 p).trans ((h p).trans (h₂.1.2.2 p).symm)))

/-- A matching problem can use any frame for the central flag.
The spare variable recovers every nearby solution exactly. -/
theorem exists_orbitFlags_recovery {C : Mat r}
    (hr : RegularAt (flagSlice a (orbitFrames a G B) (F 0)) 1 k) (hf : AnalyticAt ℂ F 0)
    (hs : ∀ᶠ t in 𝓝 0, F t ∈ orbitFrames a G B) (hk : k ≤ flagRank a F)
    (hd : C.det ≠ 0) (he : ∀ p, step a C p = step a (F 0) p) :
    ∃ q : Mat r × Vec d → Vec d, AnalyticAt ℂ q (C,0) ∧ q (C,0) = 0 ∧
      ∀ᶠ w in 𝓝 (C,0), w.1 ∈ orbitFrames a G B →
        (∀ p, step a w.1 p = step a (F (q w)) p) ∧
        ((∀ p, step a w.1 p = step a (F w.2) p) → q w = w.2) := by
  obtain ⟨u,s,hu,hu₀,hsa,hs₀,heq,hstep⟩ := orbit_parameters hr hf hs hk
  obtain ⟨H,hH,hH₀,hsolve⟩ := recover_section (hu.comp hf) hu₀ hsa hs₀ heq
  let A := fun T : Mat r => T * (C⁻¹ * F 0)
  have hc := isUnit_iff_ne_zero.mpr hd
  have hA₀ : A C = F 0 := by simp only [A,←mul_assoc,C.mul_nonsing_inv hc,one_mul]
  have hA : AnalyticAt ℂ A C := by
    have ht : AnalyticAt ℂ id C := analyticAt_id
    refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
    change AnalyticAt ℂ (fun T : Mat r => ∑ l, T i l * (C⁻¹ * F 0) l j) C
    exact Finset.analyticAt_fun_sum _ fun l _ =>
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ht i) l).mul analyticAt_const
  have heA (T : Mat r) (p : ℤ) : step a (A T) p = step a T p := by
    change step a (T * (C⁻¹ * F 0)) p = _
    rw [←mul_assoc,step_mul_congr _ (he p).symm,mul_assoc,C.nonsing_inv_mul hc,mul_one]
  have hmem (T : Mat r) (h : T ∈ orbitFrames a G B) : A T ∈ orbitFrames a G B := by
    apply mem_orbitFrames_of_step_eq _ (heA T) h
    simp only [A,Matrix.det_mul]
    exact mul_ne_zero h.1 (mul_ne_zero (C.isUnit_nonsing_inv_det hc).ne_zero hs.self_of_nhds.1)
  let j := fun w : Mat r × Vec d => (u (A w.1),w.2)
  have hfst : AnalyticAt ℂ (fun w : Mat r × Vec d => w.1) (C,0) := analyticAt_fst
  have hj : AnalyticAt ℂ j (C,0) := ((hu.comp_of_eq hA hA₀).comp_of_eq hfst rfl).prod analyticAt_snd
  have hj₀ : j (C,0) = (0,0) := by simp only [j,hA₀,hu₀]
  let q := H ∘ j
  have hq : AnalyticAt ℂ q (C,0) := hH.comp_of_eq hj hj₀
  have hq₀ : q (C,0) = 0 := (congrArg H hj₀).trans hH₀
  have ht : Tendsto j (𝓝 (C,0)) (𝓝 (0,0)) := hj₀ ▸ hj.continuousAt.tendsto
  have hqt : Tendsto q (𝓝 (C,0)) (𝓝 0) := by simpa only [hq₀] using hq.continuousAt.tendsto
  have hAt : Tendsto (fun w : Mat r × Vec d => A w.1) (𝓝 (C,0)) (𝓝 (F 0)) :=
    hA₀ ▸ hA.continuousAt.tendsto.comp continuousAt_fst
  have hqf := hAt.prodMk_nhds (hf.continuousAt.tendsto.comp hqt)
  have huf := hAt.prodMk_nhds (hf.continuousAt.tendsto.comp continuousAt_snd)
  refine ⟨q,hq,hq₀,?_⟩
  filter_upwards [ht.eventually hsolve,hqt.eventually hs,continuousAt_snd.eventually hs,
    hqf.eventually hstep,huf.eventually hstep] with w h₁ h₂ h₃ h₄ h₅ hw
  have h := hmem w.1 hw
  refine ⟨fun p => (heA w.1 p).symm.trans ((h₄ h h₂).mp h₁.1.symm p),fun he' => ?_⟩
  exact h₁.2 ((h₅ h h₃).mpr fun p => (heA w.1 p).trans (he' p)).symm

end
end ZilberPink.Coordinates
