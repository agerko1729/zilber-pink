import ZilberPink.SchneiderCount
import ZilberPink.SchneiderDiskEstimate

/-! Clearing the poles of the elliptic function on expanding disks.
The denominator stays quantitatively nonzero on a fixed disk around zero. -/

namespace ZilberPink.Schneider.Scaled

open Filter RatioLog CauchyJet
open scoped Topology
noncomputable section

variable (D : Scaled) {u β : ℂ}

theorem exists_clearance_off (hu : u ∉ D.L.lattice) (β : ℂ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ S : ℕ in atTop, ∃ f g : ℂ → ℂ,
      DiskBound f (16*S) (b (S^4)) ∧ DiskBound g (16*S) (b (S^4)) ∧
      (∀ z : ℂ, u+β*z ∉ D.L.lattice → f z = D.line u β z * g z) ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → 1 ≤ b (S^4) * ‖g z‖ := by
  let T := fun z : ℂ => u+β*z
  have hT (z) : AnalyticAt ℂ T z := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  let R := ‖u‖ + ‖β‖*16 + 1
  obtain ⟨C,hC⟩ := D.uniform_pole
  obtain ⟨c,hc⟩ := exists_lattice_disks D.L R
  obtain ⟨ρ,δ,hρ,hδ,hgap⟩ := D.exists_center_gap hu β
  let B := 2*R + |C| + ‖D.w^2‖ + δ⁻¹
  have hR : 0 ≤ R := by unfold R; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [eventually_ge_atTop 1,bound_products B c] with S hS hP
  have he : 1 ≤ (S:ℝ) := Nat.one_le_cast.mpr hS
  obtain ⟨s,hs,hs'⟩ := hc S hS
  obtain ⟨k,hk,hk'⟩ := hP
  have hj : B ≤ b k := (le_mul_of_one_le_right hB he).trans hk
  have hb : 2*R ≤ B ∧ C ≤ b k ∧ ‖D.w^2‖ ≤ b k ∧ δ⁻¹ ≤ b k := by
    unfold B at hj ⊢
    have h₁ := abs_nonneg C
    have h₂ := norm_nonneg (D.w^2)
    have h₃ := inv_nonneg.mpr hδ.le
    refine ⟨by linarith,by linarith [le_abs_self C],by linarith,by linarith⟩
  have hcost : k*(1+2*s.card) ≤ S^4 := (Nat.mul_le_mul_left k (by omega)).trans hk'
  have hden : k*(2*s.card) ≤ S^4 := (Nat.mul_le_mul_left k (by omega)).trans hcost
  have hloc (z) (hz : ‖z‖ ≤ 16*(S:ℝ)) : ‖T z‖ + 1 ≤ R*S := by
    calc
      _ ≤ (‖u‖ + ‖β‖*‖z‖) + 1 := by unfold T; rw [← norm_mul]; gcongr;exact norm_add_le _ _
      _ ≤ (‖u‖*S + ‖β‖*(16*S)) + S := by
        exact add_le_add (add_le_add (le_mul_of_one_le_right (norm_nonneg _) he)
          (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) he
      _ = _ := by unfold R;ring
  have hl (a) (ha : a ∈ s) := ((hs a).mp ha).1
  have hf (z) (hz : ‖z‖ ≤ 16*(S:ℝ)) (a) (ha : a ∈ s) : ‖T z - a‖ ≤ b k := by
    calc
      _ ≤ ‖T z‖ + ‖a‖ := norm_sub_le _ _
      _ ≤ (2*R)*S := by linarith [hloc z hz,((hs a).mp ha).2]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hb.1 (Nat.cast_nonneg _)).trans hk
  have hn (z) (hz : ‖z‖ ≤ 16*(S:ℝ)) :
      ‖D.xFn (T z)‖ ≤ b k ∨ ∃ a ∈ s, a ∈ D.L.lattice ∧ ‖D.pole a (T z)‖ ≤ b k := by
    rcases hC (T z) with h | ⟨a,ha,hd,ht⟩
    · exact .inl (h.trans hb.2.1)
    have h := norm_sub_le (T z) (T z-a)
    rw [sub_sub_cancel] at h
    exact .inr ⟨a,(hs a).mpr ⟨ha,by linarith [hloc z hz]⟩,ha,ht.trans hb.2.1⟩
  have hp : 0 < 16*(S:ℝ) := by positivity
  refine ⟨D.numerator s ∘ T,denominator s ∘ T,⟨hp,?_,?_⟩,⟨hp,?_,?_⟩,?_,?_⟩
  · intro z hz
    exact (D.analytic_numerator hl (fun h => (hs _).mpr ⟨h,by linarith [hloc z hz]⟩)).comp (hT z)
  · exact fun z hz => (D.numerator_le (hf z hz) hb.2.2.1 (hn z hz)).trans (b_mono hcost)
  · exact fun z _ => (analytic_denominator s (T z)).comp (hT z)
  · exact fun z hz => (denominator_le (hf z hz)).trans (b_mono hden)
  · intro z hz
    exact if_neg (fun h => hz (hl _ h))
  intro z hz
  have hδ' : (b k)⁻¹ ≤ δ := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ) hb.2.2.2
  have hd := denominator_ge (s:=s) (z:=T z) fun a ha => hδ'.trans (hgap z hz a (hl a ha))
  have hl' := (inv_anti₀ (b_pos _) (b_mono hden)).trans hd
  calc
    1 = b (S^4) * (b (S^4))⁻¹ := (mul_inv_cancel₀ (b_pos _).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hl' (b_pos _).le

theorem exists_clearance (hu : u ∉ D.L.lattice) (hb : β ∈ D.L.lattice) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ S : ℕ in atTop, ∃ f g : ℂ → ℂ,
      DiskBound f (16*S) (b (S^4)) ∧ DiskBound g (16*S) (b (S^4)) ∧
      (∀ i : ℕ, i < S → ∀ᶠ z in 𝓝 (i:ℂ), f z = D.line u β z * g z) ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → 1 ≤ b (S^4) * ‖g z‖ := by
  obtain ⟨ρ,hρ,h⟩ := D.exists_clearance_off hu β
  refine ⟨ρ,hρ,h.mono ?_⟩
  rintro S ⟨f,g,hf,hg,he,hd⟩
  refine ⟨f,g,hf,hg,fun i _ => ?_,hd⟩
  have hi : β * (i:ℂ) ∈ D.L.lattice := by
    simpa only [nsmul_eq_mul,mul_comm] using D.L.lattice.nsmul_mem hb i
  have hk : u+β*(i:ℂ) ∉ D.L.lattice := fun h => hu (by simpa using D.L.lattice.sub_mem h hi)
  have hc : ContinuousAt (fun z : ℂ => u+β*z) i := by fun_prop
  exact (hc.eventually (D.L.isClosed_lattice.isOpen_compl.eventually_mem hk)).mono he

end
end ZilberPink.Schneider.Scaled

namespace ZilberPink.Schneider.Curve

open Filter RatioLog CauchyJet
open scoped Topology
noncomputable section

variable (D : Curve) {u β : ℂ}

theorem exists_clearance_off (hu : u ∉ D.L.lattice) (β : ℂ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ S : ℕ in atTop, ∃ f g : ℂ → ℂ,
      DiskBound f (16*S) (b (S^4)) ∧ DiskBound g (16*S) (b (S^4)) ∧
      (∀ z : ℂ, u+β*z ∉ D.L.lattice → f z = D.line u β z * g z) ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → 1 ≤ b (S^4) * ‖g z‖ :=
  D.scaled.exists_clearance_off hu β

theorem exists_clearance (hu : u ∉ D.L.lattice) (hb : β ∈ D.L.lattice) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ S : ℕ in atTop, ∃ f g : ℂ → ℂ,
      DiskBound f (16*S) (b (S^4)) ∧ DiskBound g (16*S) (b (S^4)) ∧
      (∀ i : ℕ, i < S → ∀ᶠ z in 𝓝 (i:ℂ), f z = D.line u β z * g z) ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → 1 ≤ b (S^4) * ‖g z‖ :=
  D.scaled.exists_clearance hu hb

end
end ZilberPink.Schneider.Curve
