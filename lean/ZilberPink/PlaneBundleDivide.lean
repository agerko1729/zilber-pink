import ZilberPink.PlaneBundleFrame

/-!
# Dividing a bundle section by a vanishing linear factor
-/

namespace ZilberPink.Coordinates.PlaneBundle

open Function Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {z : ℂ} {f : ℂ → Vec r}

private theorem factor (hf : AnalyticAt ℂ f z) (hz : f z = 0) :
    ∃ g : ℂ → Vec r, AnalyticAt ℂ g z ∧ ∀ᶠ t in 𝓝 z, (t - z) • g t = f t := by
  by_cases h : ∀ᶠ t in 𝓝 z, f t = 0
  · exact ⟨fun _ => 0,analyticAt_const,h.mono fun _ he => by rw [he,smul_zero]⟩
  obtain ⟨n,g,hg,hn,he⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  cases n with
  | zero =>
    have hh := he.self_of_nhds
    rw [hz,pow_zero,one_smul] at hh
    exact (hn hh.symm).elim
  | succ n =>
    refine ⟨fun t => (t - z)^n • g t,((analyticAt_id.sub analyticAt_const).pow n).smul hg,?_⟩
    filter_upwards [he] with t ht
    rw [ht,pow_succ',mul_smul]

private theorem apply_matrix {T : ℂ → Mat r} (hT : AnalyticAt ℂ T z) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun t => (T t).mulVec (f t)) z := by
  apply analyticAt_pi_iff.mpr
  intro i
  simp only [Matrix.mulVec,dotProduct]
  exact Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hT i) j).mul
    (analyticAt_pi_iff.mp hf j)

namespace Atlas

variable {A : Atlas r}

theorem RegularSection.divide (hf : A.RegularSection f) (hz : f z = 0) :
    ∃ s : ℂ → Vec r, A.RegularSection s ∧ ∀ t, (t-z) • s t = f t := by
  obtain ⟨i,hi⟩ := A.covers z
  obtain ⟨g,hg,he⟩ := factor (hf.1 i z hi) (by rw [coord,hz,Matrix.mulVec_zero])
  let s := fun t => if t = z then (A.B i t).mulVec (g t) else (t-z)⁻¹ • f t
  have hs (t : ℂ) : (t-z) • s t = f t := by
    by_cases ht : t = z
    · simp [ht,hz]
    simp [s,ht,sub_ne_zero.mpr ht]
  have hk : ∀ᶠ t in 𝓝 z, s t = (A.B i t).mulVec (g t) := by
    filter_upwards [he,(A.opened i).mem_nhds hi] with t ht ht'
    by_cases hh : t = z
    · simp [s,hh]
    apply (smul_right_inj (sub_ne_zero.mpr hh)).mp
    rw [hs,← Matrix.mulVec_smul,ht,coord,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (A.basis i t ht')),Matrix.one_mulVec]
  have hc (j : A.ι) (t : ℂ) (ht : t ≠ z) : A.coord j s t = (t-z)⁻¹ • A.coord j f t := by
    simp only [coord,s,if_neg ht,Matrix.mulVec_smul]
  refine ⟨s,⟨?_,?_⟩,hs⟩
  · intro j u hu
    by_cases hz' : u = z
    · subst u
      apply (apply_matrix (A.transition j i z hu hi) hg).congr
      filter_upwards [hk] with t ht
      rw [coord,ht,Matrix.mulVec_mulVec]
    have ht : AnalyticAt ℂ (fun t => (t-z)⁻¹ • A.coord j f t) u :=
      ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hz')).smul (hf.1 j u hu)
    exact ht.congr ((eventually_ne_nhds hz').mono fun t h => (hc j t h).symm)
  intro j
  have ht : MeromorphicAt (fun t : ℂ => (t⁻¹ - z)⁻¹ * A.coord A.last f t⁻¹ j) 0 :=
    (((MeromorphicAt.id 0).inv.sub (MeromorphicAt.const z 0)).inv).mul (hf.2 j)
  apply ht.congr
  filter_upwards [large_inv ‖z‖] with t ht
  rw [hc _ _ (fun he => lt_irrefl _ (he ▸ ht))]
  rfl

end Atlas
end
end ZilberPink.Coordinates.PlaneBundle
