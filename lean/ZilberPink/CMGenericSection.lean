import ZilberPink.BKUReturnOrbit
import ZilberPink.GraphDifferential
import ZilberPink.ConstantRank

/-!
# Local sections of a period map of full rank

A plot attaining the dimension of a regular flag orbit has a
holomorphic right inverse on that orbit. When the domain has
the same dimension, a rational change fixing the central flag
induces an invertible analytic germ in the plot coordinates.
-/

namespace ZilberPink.Coordinates

open Set Filter LowerGauge ComplexGerms Module Function
open scoped Topology Matrix.Norms.Elementwise

noncomputable section
variable {d k r : ℕ}

private theorem exists_section {g : Vec d → Vec k} (hg : AnalyticAt ℂ g 0)
    (h₀ : g 0 = 0) (hk : k ≤ finrank ℂ (fderiv ℂ g 0).toLinearMap.range) :
    ∃ s : Vec k → Vec d, AnalyticAt ℂ s 0 ∧ s 0 = 0 ∧ ∀ᶠ t in 𝓝 0, g (s t) = t := by
  have hs : (fderiv ℂ g 0).toLinearMap.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    rwa [finrank_pi,Fintype.card_fin]
  have hr : ∀ᶠ y in 𝓝 0, finrank ℂ (fderiv ℂ g y).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ g 0).toLinearMap.range := by
    rw [hs,finrank_top]
    exact Eventually.of_forall fun _ => Submodule.finrank_le _
  obtain ⟨P,f,hf,hf₀,_,he⟩ := ConstantRank.exists_slice hg hr
  rw [h₀] at hf hf₀
  refine ⟨f ∘ P,hf.comp (P.analyticAt _),hf₀,?_⟩
  have ht := hg.hasStrictFDerivAt.map_nhds_eq_of_surj hs
  rw [h₀] at ht
  rw [←ht,eventually_map]
  exact he.symm

private theorem analytic_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A F : E → Mat r} {x : E} (ha : AnalyticAt ℂ A x) (hf : AnalyticAt ℂ F x) :
    AnalyticAt ℂ (fun t => A t * F t) x :=
  analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => by
    change AnalyticAt ℂ (fun t => ∑ l, A t i l * F t l j) x
    exact Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i) l).mul
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hf l) j)

variable {a : Fin r → ℤ} {B : Mat r} {G : Set (Mat r)} {F : Vec d → Mat r}

private theorem parameter_rank (hf : AnalyticAt ℂ F 0) (hd : (F 0).det ≠ 0)
    {A : Vec k → Mat r} (hA : AnalyticAt ℂ A 0) (h₀ : (A 0).det ≠ 0)
    {g : Vec d → Vec k} (hg : AnalyticAt ℂ g 0) (hz : g 0 = 0)
    (he : ∀ᶠ t in 𝓝 0, ∀ p, step a (A (g t)) p = step a (F t) p) :
    flagRank a F ≤ finrank ℂ (fderiv ℂ g 0).toLinearMap.range := by
  have h (i j) := analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hA i) j
  have hc : flagKernel a (A ∘ g) = flagKernel a F := flagKernel_eq
    (fun i j => (h i j).comp_of_eq hg hz) (by rwa [comp_apply,hz])
    (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hf i) j) hd he
  have hi : (fderiv ℂ g 0).toLinearMap.ker ≤ (flagDerivative a F).ker := by
    intro v hv
    change fderiv ℂ g 0 v = 0 at hv
    change flagDerivative a F v = 0
    rw [flagDerivative_eq_zero_iff hd,←hc]
    have ht : (0 : Vec k) ∈ flagKernel a A := (flagDerivative_eq_zero_iff h₀ _).mp (map_zero _)
    simpa only [flagKernel,mem_setOf_eq,tangent_comp_analytic h hg hz,comp_apply,hz,hv] using ht
  have h₁ := Submodule.finrank_mono hi
  have h₂ := (fderiv ℂ g 0).toLinearMap.finrank_range_add_finrank_ker
  have h₃ := (flagDerivative a F).finrank_range_add_finrank_ker
  unfold flagRank
  omega

theorem exists_orbitFlags_section
    (hr : RegularAt (flagSlice a (orbitFrames a G B) (F 0)) 1 k) (hf : AnalyticAt ℂ F 0)
    (hs : ∀ᶠ t in 𝓝 0, F t ∈ orbitFrames a G B) (hk : k ≤ flagRank a F) :
    ∃ q : Mat r → Vec d, AnalyticAt ℂ q (F 0) ∧ q (F 0) = 0 ∧
      ∀ᶠ A in 𝓝 (F 0), A ∈ orbitFrames a G B → ∀ p, step a A p = step a (F (q A)) p := by
  let C := F 0
  have hd : C.det ≠ 0 := hs.self_of_nhds.1
  let v := sliceCoordinates a C
  have hv : AnalyticAt ℂ v C := analytic_sliceCoordinates a hd
  have hv₀ : v C = 1 := sliceCoordinates_self a hd
  obtain ⟨ψ,b,hψ,hb,h₀,hj,hc⟩ := hr
  have hb₀ : b 1 = 0 := by rw [←h₀]; exact hj.self_of_nhds.2
  let u := b ∘ v
  have hu : AnalyticAt ℂ u C := hb.comp_of_eq hv hv₀
  have hu₀ : u C = 0 := by simp only [u,comp_apply,hv₀,hb₀]
  let M := fun t => C * ψ t
  have hM : AnalyticAt ℂ M 0 := analytic_product analyticAt_const hψ
  have hM₀ : M 0 = C := by simp only [M,h₀,mul_one]
  have ha : ∀ᶠ A in 𝓝 C, A ∈ orbitFrames a G B → ∀ p, step a (M (u A)) p = step a A p := by
    have hlim : Tendsto v (𝓝 C) (𝓝 1) := by rw [←hv₀];exact hv.continuousAt
    filter_upwards [eventually_sliceCoordinates a hd,hlim.eventually hc] with A h he hA
    have hq : (C * v A).det ≠ 0 := by rw [Matrix.det_mul];exact mul_ne_zero hd h.1
    have hmem : v A ∈ flagSlice a (orbitFrames a G B) C :=
      ⟨h.1,h.2.1,mem_orbitFrames_of_step_eq hq h.2.2 hA⟩
    change ∀ p, step a (C * ψ (b (v A))) p = step a A p
    rw [he hmem]
    exact h.2.2
  let g := u ∘ F
  have hg : AnalyticAt ℂ g 0 := hu.comp hf
  have hi : ∀ᶠ t in 𝓝 0, ∀ p, step a (M (g t)) p = step a (F t) p :=
    hs.mp (hf.continuousAt.eventually ha)
  obtain ⟨s,hb,hz,he⟩ := exists_section hg hu₀
    (hk.trans (parameter_rank hf hd hM (by rwa [hM₀]) hg hu₀ hi))
  have hlim : Tendsto u (𝓝 C) (𝓝 0) := by rw [←hu₀];exact hu.continuousAt
  have ht : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [hz] using hb.continuousAt.tendsto
  refine ⟨s ∘ u,hb.comp_of_eq hu hu₀,by change s (u C) = 0; rw [hu₀,hz],?_⟩
  filter_upwards [ha,hlim.eventually he,hlim.eventually (ht.eventually hi)] with A hA heq hstep h p
  rw [heq] at hstep
  exact (hA h p).symm.trans (hstep p)

theorem RationalChange.exists_analytic_return (e : RationalChange r) (hG : RationalGroup G)
    (he : MapsTo e.act G G) (hb : B.det ≠ 0)
    (hr : RegularAt (flagSlice a (orbitFrames a (realIdentityGroup G) B) (F 0)) 1 d)
    (hf : AnalyticAt ℂ F 0) (hs : ∀ᶠ t in 𝓝 0, F t ∈ orbitFrames a (realIdentityGroup G) B)
    (hk : d ≤ flagRank a F) (hfix : ∀ p, step a (e.l * F 0) p = step a (F 0) p) :
    ∃ h : Vec d → Vec d, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ Injective (fderiv ℂ h 0) ∧
      ∀ᶠ t in 𝓝 0, ∀ p, step a (e.l * F t) p = step a (F (h t)) p := by
  obtain ⟨q,hq,hq₀,hsec⟩ := exists_orbitFlags_section hr hf hs hk
  let C := e.l * F 0
  have hd : C.det ≠ 0 := by rw [Matrix.det_mul];exact mul_ne_zero e.det_left_ne_zero hs.self_of_nhds.1
  have hi := isUnit_iff_ne_zero.mpr hd
  have ht := e.maps_real_orbit_of_meeting hG hG he hb hs.self_of_nhds
    (mem_orbitFrames_of_step_eq hd hfix hs.self_of_nhds)
  let A := fun t => e.l * F t * C⁻¹ * F 0
  have h₀ : A 0 = F 0 := by
    change C * C⁻¹ * F 0 = F 0
    rw [C.mul_nonsing_inv hi,one_mul]
  have hA : AnalyticAt ℂ A 0 := analytic_product
    (analytic_product (analytic_product analyticAt_const hf) analyticAt_const) analyticAt_const
  have ha (t : Vec d) (p : ℤ) : step a (A t) p = step a (e.l * F t) p := by
    change step a ((e.l * F t * C⁻¹) * F 0) p = _
    rw [step_mul_congr _ (hfix p).symm,show e.l * F 0 = C from rfl,mul_assoc,C.nonsing_inv_mul hi,mul_one]
  have hdet : ∀ᶠ t in 𝓝 0, (A t).det ≠ 0 := by
    have hd' : (A 0).det ≠ 0 := by rw [h₀];exact hs.self_of_nhds.1
    exact (continuous_id.matrix_det.continuousAt.comp hA.continuousAt).eventually_ne hd'
  have hlim : Tendsto A (𝓝 0) (𝓝 (F 0)) := by rw [←h₀]; exact hA.continuousAt
  let h := q ∘ A
  have hh : AnalyticAt ℂ h 0 := hq.comp_of_eq hA h₀
  have hz : h 0 = 0 := by simp only [h,comp_apply,h₀,hq₀]
  have hm : ∀ᶠ t in 𝓝 0, ∀ p, step a (e.l * F t) p = step a (F (h t)) p := by
    filter_upwards [hs,hdet,hlim.eventually hsec] with t h₁ h₂ h₃ p
    exact (ha t p).symm.trans (h₃ (mem_orbitFrames_of_step_eq h₂ (ha t) (ht h₁)) p)
  refine ⟨h,hh,hz,?_,hm⟩
  have hd' : (e.v * F 0).det ≠ 0 := by
    rw [Matrix.det_mul];exact mul_ne_zero e.reverse.det_left_ne_zero hs.self_of_nhds.1
  have hback : ∀ᶠ t in 𝓝 0, ∀ p, step a (e.v * F (h t)) p = step a (F t) p := by
    filter_upwards [hm] with t heq p
    rw [step_mul_congr _ (heq p).symm,←mul_assoc,e.vl,one_mul]
  have hdim := hk.trans (parameter_rank hf hs.self_of_nhds.1
    (A := fun t => e.v * F t) (analytic_product analyticAt_const hf) hd' hh hz hback)
  apply LinearMap.injective_iff_surjective.mpr
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  rwa [finrank_pi,Fintype.card_fin]

end
end ZilberPink.Coordinates
