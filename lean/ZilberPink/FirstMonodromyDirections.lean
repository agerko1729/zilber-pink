import ZilberPink.FirstMonodromyFinite

/-! Directional derivatives in a general normed complex parameter space. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open Coordinates Filter PathCover Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {P : Finset ℂ} {r : ℕ} {x : punctured P} {S : Set (Path x x)}
    {A : Z × ℂ → Mat r} {L : Z → Mat r} {a : Z}

theorem LoopTests.directions (hS : LoopTests P x S) (ha : ∀ z ∉ P, AnalyticAt ℂ A (a,z))
    (hl : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0) (v : Z) :
    Framed P (fun z => A (a,z)) (fun z => fderiv ℂ A (a,z) (v,0)) x.val (fderiv ℂ L a v * (L a)⁻¹) ↔
      ∀ γ ∈ S, fderiv ℂ (framedReturn A γ L) a v = 0 := by
  let c := fun t : ℂ => a + t • v
  have hc : AnalyticAt ℂ c 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hc₀ : c 0 = a := by simp [c]
  have hc' : HasDerivAt c v 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add a
  let B := fun p : ℂ × ℂ => A (c p.1,p.2)
  let K := fun t => L (c t)
  have hb (z : ℂ) (hz : z ∉ P) : AnalyticAt ℂ B (0,z) :=
    (ha z hz).comp_of_eq ((hc.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) (by simp [hc₀])
  have hK : AnalyticAt ℂ K 0 := hl.comp_of_eq hc hc₀
  have hk₀ : K 0 = L a := by simp [K,hc₀]
  have hk : deriv K 0 = fderiv ℂ L a v := (hl.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hc' hc₀.symm).deriv
  have hB (z : ℂ) (hz : z ∉ P) : parameterDerivative B 0 z = fderiv ℂ A (a,z) (v,0) :=
    (parameter_deriv (hb z hz)).unique ((ha z hz).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _
      (hc'.prodMk (hasDerivAt_const (0:ℂ) z)) (by simp [hc₀]))
  have hj (γ : Path x x) : HasDerivAt (framedReturn B γ K) (fderiv ℂ (framedReturn A γ L) a v) 0 := by
    have hh := analytic_framedReturn γ (fun s => ha _ (γ s).property) hl hd
    exact hh.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hc' hc₀.symm
  have ht := hS r B K 0 hb hK (by rwa [hk₀])
  rw [hk,hk₀] at ht
  have he (F : ℂ → Mat r) : Solution P (fun z => B (0,z)) (parameterDerivative B 0) F ↔
      Solution P (fun z => A (a,z)) (fun z => fderiv ℂ A (a,z) (v,0)) F := by
    refine forall_congr' fun z => imp_congr_right fun hz => ?_
    simp only [SolvesAt,show B (0,z) = A (a,z) by simp [B,hc₀],hB z hz]
  simp only [Framed,he] at ht
  refine ht.trans (forall_congr' fun γ => imp_congr_right fun _ => ?_)
  exact ⟨fun h => (hj γ).unique h,fun h => h ▸ hj γ⟩

end
end ZilberPink.Fuchsian.Infinitesimal
