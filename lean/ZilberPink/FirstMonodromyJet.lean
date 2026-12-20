import ZilberPink.FirstMonodromyCharts
import ZilberPink.FirstMonodromyPath

/-! The first-order fundamental system on a continuous path. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open DiskFlow Coordinates Filter unitInterval Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {A B : ℂ → Mat r} {D : Set ℂ} {x y : D} {γ : Path x y}
    {u f : I → Mat r} {p : I → Mat r × Mat r}

theorem Along.linear_det (h : Along (LinearAt A) γ u) (ha : AnalyticOnNhd ℂ A D)
    (h₀ : (u 0).det ≠ 0) (t : I) : (u t).det ≠ 0 := by
  let E := fun s => (u s).det ≠ 0
  have he : IsLocallyConstant E := (IsLocallyConstant.iff_eventually_eq _).mpr fun s => by
    obtain ⟨F,hF,hh⟩ := h s
    obtain ⟨U,hU,hk⟩ := exists_fundamental (ha _ (γ s).property)
    have hl : ∀ᶠ z in 𝓝 (γ s).val, LinearAt A (fun w => U w * u s) z := by
      filter_upwards [hk] with z hz
      exact (hz.2.mul_const (u s)).congr_deriv (mul_assoc _ _ _)
    have hj := linear_eq_germ (ha _ (γ s).property) hF hl (by rw [hU,one_mul,hh.self_of_nhds])
    filter_upwards [hh,(continuous_subtype_val.comp γ.continuous).continuousAt.eventually (hk.and hj)] with v hv hw
    apply propext
    change (u v).det ≠ 0 ↔ (u s).det ≠ 0
    rw [hv,show F (γ v).val = U (γ v).val * u s from hw.2,det_mul]
    exact ⟨right_ne_zero_of_mul, mul_ne_zero hw.1.1⟩
  change E t
  rw [he.apply_eq_of_preconnectedSpace t 0]
  exact h₀

theorem Along.toJet (h : Along (LinearAt A) γ u) (hf : Along (SolvesAt A B) γ f)
    (hu : ∀ t, (u t).det ≠ 0) : Along (JetAt A B) γ (fun s => (u s,f s * u s)) := by
  intro s
  obtain ⟨U,hU,hu'⟩ := h s
  obtain ⟨F,hF,hf'⟩ := hf s
  have he : (U (γ s).val).det ≠ 0 := by rw [← hu'.self_of_nhds];exact hu s
  have hd : ContinuousAt (fun z => (U z).det) (γ s).val :=
    continuous_id.matrix_det.continuousAt.comp hU.self_of_nhds.continuousAt
  refine ⟨fun z => (U z,F z * U z),?_,?_⟩
  · filter_upwards [hU,hF,hd.eventually_ne he] with z h₁ h₂ h₃
    exact h₂.jet ⟨h₃,h₁⟩
  filter_upwards [hu',hf'] with t ht hj
  rw [ht,hj]

theorem Along.toLinear (h : Along (JetAt A B) γ p) : Along (LinearAt A) γ (fun s => (p s).1) := by
  intro s
  obtain ⟨q,hq,hh⟩ := h s
  exact ⟨fun z => (q z).1,hq.mono fun _ hk => hk.1.2,hh.mono fun _ hk => congrArg Prod.fst hk⟩

theorem Along.jet_det (h : Along (JetAt A B) γ p) (s : I) : (p s).1.det ≠ 0 := by
  obtain ⟨q,hq,hh⟩ := h s
  rw [hh.self_of_nhds]
  exact hq.self_of_nhds.1.1

theorem Along.toSolution (h : Along (JetAt A B) γ p) :
    Along (SolvesAt A B) γ (fun s => (p s).2 * (p s).1⁻¹) := by
  intro s
  obtain ⟨q,hq,hh⟩ := h s
  exact ⟨fun z => (q z).2 * (q z).1⁻¹,hq.mono fun _ hk => hk.solves,
    hh.mono fun _ hk => congrArg (fun a : Mat r × Mat r => a.2 * a.1⁻¹) hk⟩

theorem exists_jet (ha : AnalyticOnNhd ℂ A D) (hb : AnalyticOnNhd ℂ B D) (γ : Path x y) (E : Mat r) :
    ∃! p, Along (JetAt A B) γ p ∧ p 0 = (1,E) := by
  obtain ⟨u,hu,hu₀,_⟩ := (linearTable ha).transport.continuation γ 1
  obtain ⟨f,hf,hf₀,_⟩ := (solutionTable ha hb).transport.continuation γ E
  have hd := hu.linear_det ha (by simp [hu₀])
  refine ⟨_,⟨hu.toJet hf hd,by simp only [hu₀,hf₀,mul_one]⟩,?_⟩
  rintro p ⟨hp,hp₀⟩
  have h₁ := (linearTable ha).eq_of_same hp.toLinear hu (s:=0) (by rw [hp₀,hu₀])
  have h₂ := (solutionTable ha hb).eq_of_same hp.toSolution hf (s:=0) (by simp [hp₀,hf₀])
  funext t
  have he : (p t).1 = u t := congrFun h₁ t
  have hk : (p t).2 * (p t).1⁻¹ = f t := congrFun h₂ t
  exact Prod.ext he (by rw [← hk,← he,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hp.jet_det t)),mul_one])

end
end ZilberPink.Fuchsian.Infinitesimal
