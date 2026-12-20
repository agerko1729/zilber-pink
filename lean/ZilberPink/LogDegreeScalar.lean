import ZilberPink.ACXEnds
import ZilberPink.ACXRational

/-!
# Holomorphic extension through a finite set of poles

The local pole coefficients are recorded in the coordinate z−p.
-/

namespace ZilberPink.Coordinates.LogDegree

open Set Filter Fuchsian
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {f r : ℂ → ℂ}

structure Simple (P : Finset ℂ) (f r : ℂ → ℂ) : Prop where
  analytic : ∀ z ∉ P, AnalyticAt ℂ f z
  residue : ∀ z ∈ P, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z = r z ∧ ∀ᶠ t in 𝓝[≠] z, (t-z)*f t = g t

theorem exists_entire (h : ∀ z, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ t in 𝓝 z, t ∉ P → g t = f t) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ ∀ z ∉ P, g z = f z := by
  choose g ha he using h
  have hh (z) (hz : z ∉ P) : g z z = f z := (he z).self_of_nhds hz
  refine ⟨fun z => g z z,fun z => (ha z).congr ?_,hh⟩
  filter_upwards [he z,eventually_nhdsWithin_iff.mp (eventually_off P z)] with t ht ho
  by_cases hn : t = z
  · rw [hn]
  exact (ht (ho hn)).trans (hh t (ho hn)).symm

theorem Simple.cleared (h : Simple P f r) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ ∀ z ∉ P, g z = poles P z * f z := by
  apply exists_entire
  intro z
  by_cases hz : z ∈ P
  · obtain ⟨g,hg,_,he⟩ := h.residue z hz
    refine ⟨_,(analyticAt_poles (P.erase z) z).mul hg,?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht hn
    change poles (P.erase z) t * g t = _
    rw [← ht (fun he => hn (he.symm ▸ hz)),← mul_assoc,show poles (P.erase z) t * (t-z) = poles P t from
      Finset.prod_erase_mul _ _ hz]
  exact ⟨_,(analyticAt_poles P z).mul (h.analytic z hz),.of_forall fun _ _ => rfl⟩

def principal (P : Finset ℂ) (r : ℂ → ℂ) (z : ℂ) : ℂ := ∑ p ∈ P, r p / (z-p)

theorem analytic_principal {z : ℂ} (hz : z ∉ P) : AnalyticAt ℂ (principal P r) z :=
  P.analyticAt_fun_sum fun _ hp => analyticAt_const.div (analyticAt_id.sub analyticAt_const)
    (sub_ne_zero.mpr (fun he => hz (he.symm ▸ hp)))

theorem Simple.remainder (h : Simple P f r) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧ ∀ z ∉ P, g z = f z - principal P r z := by
  apply exists_entire
  intro z
  by_cases hz : z ∈ P
  · obtain ⟨g,⟨s,hg⟩,hr,he⟩ := h.residue z hz
    have hd : AnalyticAt ℂ (dslope g z) z := ⟨_,hg.has_fpower_series_dslope_fslope⟩
    refine ⟨_,hd.sub (analytic_principal (r := r) (Finset.notMem_erase z P)),?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht hn
    have hn' : t ≠ z := fun he => hn (he.symm ▸ hz)
    have hu := sub_smul_dslope g z t
    rw [smul_eq_mul,hr,← ht hn'] at hu
    have heq : dslope g z t = f t - r z / (t-z) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hn')
      rw [hu,mul_sub,mul_div_cancel₀ _ (sub_ne_zero.mpr hn')]
    change dslope g z t - principal (P.erase z) r t = _
    rw [heq,sub_sub,show r z / (t-z) + principal (P.erase z) r t = principal P r t from
      Finset.add_sum_erase P (fun p => r p / (t-p)) hz]
  exact ⟨_,(h.analytic z hz).sub (analytic_principal hz),.of_forall fun _ _ => rfl⟩

end
end ZilberPink.Coordinates.LogDegree
