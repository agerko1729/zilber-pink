import ZilberPink.NeatMarkerLambda
import ZilberPink.CMExplicitInvariant

/-! Uncountably many imaginary slopes occur near the middle elliptic parameter. -/

namespace ZilberPink.Legendre.NeatMarker

open Function Set Filter
open scoped Topology
noncomputable section

def slope (s : ℂ) := (Patch.pick (lam s)).value (lam s)

private theorem attainable {w : ℂ} (hw : w ≠ 0) : ∃ s, lam s = w := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (1-w) (by decide : 0 < 2)
  have hn : 1 + y ≠ 0 := by
    intro h
    apply hw
    linear_combination hy - (y-1)*h
  have he : 1 + (x / (1+y))^2 = 2 / (1+y) := by
    field_simp
    linear_combination hx + hy
  refine ⟨x / (1+y),?_⟩
  rw [← square,he,show 2*(x/(1+y))/(2/(1+y)) = x by field_simp,hx]

private theorem attained : ∀ᶠ z in 𝓝 Complex.I, ∃ s, lam s ≠ 0 ∧ lam s ≠ 1 ∧ slope s = z := by
  rw [← tau_half,← (analytic_tau cut_half).hasStrictDerivAt.map_nhds_eq (tau_deriv_ne cut_half),eventually_map]
  have h : ∀ᶠ t : ℂ in 𝓝 (1/2), t.re ∈ Ioo (0 : ℝ) 1 :=
    Complex.continuous_re.continuousAt (isOpen_Ioo.mem_nhds (by norm_num))
  filter_upwards [h] with t ht
  have h₀ : t ≠ 0 := by rintro rfl; simp at ht
  have h₁ : t ≠ 1 := by rintro rfl; simp at ht
  obtain ⟨s,hs⟩ := attainable h₀
  refine ⟨s,hs.symm ▸ h₀,hs.symm ▸ h₁,?_⟩
  rw [slope,hs,Patch.pick,if_neg (not_lt_of_ge ht.1.le),if_neg (not_lt_of_ge ht.2.le)]
  rfl

def slopes (D : Set ℂ) : Set ℂ :=
  {z | 0 < z.im ∧ star z = -z ∧ ∃ s ∉ D, lam s ≠ 0 ∧ lam s ≠ 1 ∧ slope s = z}

theorem not_countable_slopes {D : Set ℂ} (hD : D.Countable) : ¬ (slopes D).Countable := by
  intro hc
  let T := Complex.im '' (slopes D ∪ slope '' D)
  have ht : T.Countable := (hc.union (hD.image _)).image _
  have h : ∀ᶠ y : ℝ in 𝓝 1, y ∈ T := by
    let f := fun t : ℝ => (t : ℂ)*Complex.I
    have hf : Tendsto f (𝓝 1) (𝓝 Complex.I) := by
      have h' : Continuous f := by fun_prop
      simpa [f] using h'.tendsto 1
    filter_upwards [hf.eventually attained,eventually_gt_nhds (by norm_num : (0:ℝ) < 1)] with y hy hp
    obtain ⟨s,h₀,h₁,hs⟩ := hy
    refine ⟨f y,?_,by simp [f]⟩
    by_cases hn : s ∈ D
    · exact Or.inr ⟨s,hn,hs⟩
    exact Or.inl ⟨by simpa [f] using hp,by simp [f],s,hn,h₀,h₁,hs⟩
  exact (mem_closure_iff_frequently.mp (ht.dense_compl ℝ 1)) (h.mono fun _ hy hn => hn hy)

end
end ZilberPink.Legendre.NeatMarker
