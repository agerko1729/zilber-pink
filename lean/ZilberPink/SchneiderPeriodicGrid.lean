import ZilberPink.SchneiderGridProduct

/-! At each integer node the cleared signal has the same analytic
germ up to its denominator. -/

namespace ZilberPink.Schneider.Curve

open Filter CauchyJet RatioLog
open scoped Topology
noncomputable section

variable (D : Curve) {u β : ℂ}

theorem line_at_node (hb : β ∈ D.L.lattice) (i : ℕ) (z : ℂ) :
    D.line u β (i+z) = D.line u β z := by
  have ht : (i:ℂ)*β ∈ D.L.lattice := by simpa only [nsmul_eq_mul] using D.L.lattice.nsmul_mem hb i
  rw [line,line,show u+β*(i+z) = (u+β*z)+i*β by ring,D.x_add _ ht]

theorem periodic_grid (hu : u ∉ D.L.lattice) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ S : ℕ in atTop, ∀ (m L H : ℕ) (c : Grid L → ℤ),
      L*L ≤ 2^m → (∀ i, ‖(c i:ℂ)‖ ≤ b H) → ∃ f g : ℂ → ℂ,
        DiskBound f (16*S) (b (H+m+2*L*S^4)) ∧ DiskBound g (16*S) (b (2*L*S^4)) ∧
        (∀ z, ‖z‖ ≤ ρ → 1 ≤ b (2*L*S^4)*‖g z‖) ∧
        ∀ i : ℕ, i < S → shift f i =ᶠ[𝓝 0] fun z => shift g i z * D.signal u c D.tau z := by
  have h₁ : (1:ℂ) ∈ D.L.lattice := by simpa only [D.first] using D.L.ω₁_mem_lattice
  have h₂ : D.tau ∈ D.L.lattice := D.L.ω₂_mem_lattice
  obtain ⟨r,hr,h⟩ := D.exists_clearance hu h₁
  obtain ⟨s,hs,h'⟩ := D.exists_clearance hu h₂
  refine ⟨min r s,lt_min hr hs,?_⟩
  filter_upwards [h,h'] with S hS hS' m L H c hL hc
  obtain ⟨f,g,hf,hg,he,hd⟩ := hS
  obtain ⟨a,d,ha,hk,he',hd'⟩ := hS'
  have hb := gridDenominator L hg hk (ρ := min r s)
    (fun z hz => hd z (hz.trans (min_le_left _ _))) (fun z hz => hd' z (hz.trans (min_le_right _ _)))
  refine ⟨_,_,gridProduct_le hL hc hf hg ha hk,hb.1,hb.2,fun i hi => ?_⟩
  have ht : Tendsto (fun z : ℂ => i+z) (𝓝 0) (𝓝 (i:ℂ)) := by
    simpa only [add_zero] using (show ContinuousAt (fun z : ℂ => i+z) 0 from continuousAt_const.add continuousAt_id).tendsto
  filter_upwards [ht.eventually (he i hi),ht.eventually (he' i hi)] with z hz hz'
  rw [D.line_at_node h₁ i z] at hz
  rw [D.line_at_node h₂ i z] at hz'
  exact gridProduct_eq hz hz'

end
end ZilberPink.Schneider.Curve
