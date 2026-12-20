import ZilberPink.BoundaryPositivityCauchy
import ZilberPink.BoundaryPositivityGauge

/-! Joint extension of single-valued comparison matrices in a varying
logarithmic family with normalized residues. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Filter Matrix LogDegree Fuchsian.DiskFlow
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E} {r : ℕ}
  {A B G : ℂ × E → Mat r}

def Comparisons (s : E) (A B G : ℂ × E → Mat r) : Prop :=
  ∀ᶠ y in 𝓝 s, NormalAt (fun z => A (z,y)) 0 ∧ NormalAt (fun z => B (z,y)) 0 ∧
    ∀ᶠ z in 𝓝[≠] 0, Between (fun q => A (q,y)) (fun q => B (q,y)) (fun q => G (q,y)) z ∧ (G (z,y)).det ≠ 0

theorem Comparisons.extends (h : Comparisons s A B G)
    (ha : ∀ᶠ t in 𝓝 (0,s), t.1 ≠ 0 → AnalyticAt ℂ G t) :
    ∃ C : ℂ × E → Mat r, AnalyticAt ℂ C (0,s) ∧ (C (0,s)).det ≠ 0 ∧
      ∀ᶠ t in 𝓝 (0,s), t.1 ≠ 0 → C t = G t := by
  have hf : ∀ᶠ y in 𝓝 s, ∃ H : ℂ → Mat r, AnalyticAt ℂ H 0 ∧ (H 0).det ≠ 0 ∧
      H =ᶠ[𝓝[≠] 0] fun z => G (z,y) := by
    filter_upwards [h] with y hy
    obtain ⟨H,hH,hd,he⟩ := removable_isomorphism hy.1 hy.2.1 (hy.2.2.mono fun _ h => h.1) (hy.2.2.mono fun _ h => h.2)
    exact ⟨H,analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => analytic_entry hH i j,hd,he⟩
  have hij (i j : Fin r) : ∃ c : ℂ × E → ℂ, AnalyticAt ℂ c (0,s) ∧
      ∀ᶠ t in 𝓝 (0,s), t.1 ≠ 0 → c t = G t i j := by
    apply removable_family (f:=fun t => G t i j)
    · filter_upwards [ha] with t ht hn
      exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (ht hn) i) j
    filter_upwards [hf] with y hy
    obtain ⟨H,hH,_,he⟩ := hy
    exact ⟨_,analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hH i) j,
      he.mono fun z hz => congrArg (fun M : Mat r => M i j) hz⟩
  choose c hc he using hij
  let C : ℂ × E → Mat r := fun t i j => c i j t
  have hC : AnalyticAt ℂ C (0,s) := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hc i)
  have hh : ∀ᶠ t in 𝓝 (0,s), t.1 ≠ 0 → C t = G t := by
    filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (he i))] with t ht hn
    exact Matrix.ext fun i j => ht i j hn
  refine ⟨C,hC,?_,hh⟩
  obtain ⟨H,hH,hd,he'⟩ := hf.self_of_nhds
  have ht : Tendsto (fun z : ℂ => (z,s)) (𝓝[≠] 0) (𝓝 (0,s)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have he'' : ∀ᶠ z in 𝓝[≠] (0:ℂ), C (z,s) = H z := by
    filter_upwards [ht.eventually hh,he',self_mem_nhdsWithin] with z h₁ h₂ hz
    exact (h₁ hz).trans h₂.symm
  have hk : C (0,s) = H 0 := tendsto_nhds_unique_of_frequently_eq
    (hC.continuousAt.tendsto.comp ht) (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he''.frequently
  rwa [hk]

end
end ZilberPink.Coordinates.BoundaryPositivity
