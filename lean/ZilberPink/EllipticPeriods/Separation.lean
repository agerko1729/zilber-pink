import ZilberPink.EllipticPeriods.Perturbation
import ZilberPink.EllipticPeriods.Arithmetic
import ZilberPink.SchneiderScaled

/-!
# Arithmetic propagation up to the stopping order
-/

namespace ZilberPink.Schneider.ExpPeriod

open Filter Set RatioLog
open scoped Topology
noncomputable section

open CauchyJet

variable {K : Type} [Field K] [NumberField K] {m k : ℕ} {D : Germ}
    {β : ℂ} {F : Seed K m} {σ : K →+* ℂ}

theorem Matches.no_propagation (hF : Matches F σ D β) (h : Scales m k)
    (hk : Module.finrank ℚ K ≤ k) (hβ : β ≠ 0)
    (he : ∀ (T : ℕ) (c : Grid (m^10) → ℤ), m^19 ≤ T → T ≤ m^66 →
      (∀ i, ‖(c i:ℂ)‖ ≤ RatioLog.b (seedCost m)) →
      (∀ r < 2*T, coefficient (D.signal c β) r = 0) →
      ∀ r ≤ 2*T+1, RatioLog.b (budget m k T) * ‖coefficient (D.signal c β) r‖ < 1) : False := by
  have ht := h.inc (by decide : 19 ≤ 66)
  have hs : 6*Module.finrank ℚ K*(2*m^19) < m^10*m^10 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)).trans_lt h.surplus
  obtain ⟨c,hc,hb,hc'⟩ := exists_auxiliary F h.card (h.small (by omega)) hs
  change ∀ i, |c i| ≤ 2^(seedCost m) at hb
  have hb' (i) : ‖(c i:ℂ)‖ ≤ RatioLog.b (seedCost m) := by rw [Complex.norm_intCast,RatioLog.b]; exact_mod_cast hb i
  have hi (T : ℕ) (hT : m^19 ≤ T) : T ≤ m^66 → ∀ r < 2*T, coefficient (D.signal c β) r = 0 := by
    induction T, hT using Nat.le_induction with
    | base => exact fun _ r hr => hF.vanish (hc' r hr)
    | succ T hT ih =>
      intro hT' r hr
      have hd : T ≤ m^66 := by omega
      have hr' : r ≤ 2*T+1 := by omega
      exact hF.zero_test hk h.card (h.small (by omega)) hb (h.test_le hT hr')
        (he T c hT hd hb' (ih hd) r hr')
  obtain ⟨r,hr,hne⟩ := D.nonzero_signal hβ hc
  have hu := hr.trans h.stopping
  have hp := h.pos ht
  exact hne (hi _ ht le_rfl _ (by omega))

end
end ZilberPink.Schneider.ExpPeriod

/-!
# A separation bound for a fixed period divided by the exponential period

The scaled lattice has algebraic invariants. Both the denominator
size and the degree of the approximant may vary. The auxiliary
functions have a common period at the target slope even when the
elliptic curve has complex multiplication.
-/

namespace ZilberPink.Schneider.ExpPeriod

open Filter RatioLog
open scoped Topology
noncomputable section

theorem Germ.separation (D : Germ) {γ : ℂ} (hγ : γ ≠ 0) (hω : D.w*γ*turn ∈ D.L.lattice) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℂ, Bounded β m m → (b (m^216))⁻¹ < ‖β-γ‖ := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (D.extrapolation hω)
  filter_upwards [D.fields,cube_scales,power_large ‖γ‖⁻¹ 0,eventually_ge_atTop n]
    with m hfield h hp hm β hb
  by_contra! herr
  have hβ : β ≠ 0 := by
    rintro rfl
    rw [pow_zero,mul_one] at hp
    have ht : m ≤ m^216 := Nat.le_self_pow (by decide) m
    have hv := (inv_lt_comm₀ (b_pos _) (norm_pos_iff.mpr hγ)).mpr (hp.trans_le (b_mono ht))
    rw [zero_sub,norm_neg] at herr
    exact hv.not_ge herr
  obtain ⟨K,hK,F,hdeg,hF⟩ := hfield β hb
  letI := hK
  have hi : m ≤ m^3 := Nat.le_self_pow (by decide) m
  obtain ⟨F',hF'⟩ := hF.enlarge hi
  apply hF'.no_propagation h hdeg hβ
  intro T c hT hT' hc hz r hr
  have R := h.room (h.pos hT) hT'
  have hs : m^3 ≤ (m^3)^2 := Nat.le_self_pow (by decide) _
  have he : ‖β-γ‖ ≤ (b ((m^3)^72))⁻¹ := by rw [←pow_mul];exact herr
  have hh := hn _ (hm.trans hi) _ _ _ _ T _ _ β c R hs h.card (h.allowance hT) he hc hz r hr
  exact (mul_le_mul_of_nonneg_left hh (b_pos _).le).trans_lt R.zero_error

variable (L : PeriodPair) {w ω : ℂ} (hw : w ≠ 0) (hg : IsAlgebraic ℚ (L.g₂*w^4))
  (hh : IsAlgebraic ℚ (L.g₃*w^6)) (hω : ω ∈ L.lattice) (hn : ω ≠ 0)
include hw hg hh hω hn

theorem period_bound :
    ∃ C : ℕ, ∀ k β, Bounded β k k → (b (C*k^216))⁻¹ < ‖β-ω/(w*turn)‖ := by
  obtain ⟨u,hu,_,hx,hy⟩ := center L hw hg hh
  let D : Germ := ⟨L,w,u,hw,hu,hg,hx,hy⟩
  let γ := ω/(w*turn)
  have hγ : γ ≠ 0 := div_ne_zero hn (mul_ne_zero hw turn_ne)
  have he : D.w*γ*turn = ω := by change w*(ω/(w*turn))*turn=ω; field_simp [hw,turn_ne]
  obtain ⟨n,h⟩ := eventually_atTop.mp (D.separation hγ (he.symm ▸ hω))
  refine ⟨(n+1)^216,fun k β hb => ?_⟩
  have hk : 0 < k := by
    obtain ⟨K,hK,_,_,hd,_⟩ := hb
    letI := hK
    exact Module.finrank_pos.trans_le hd
  have hi : k ≤ (n+1)*k := Nat.le_mul_of_pos_left _ (by omega)
  have hj : n ≤ (n+1)*k := (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ hk)
  rw [←mul_pow]
  exact h _ hj β (hb.mono hi hi)

theorem period_transcendental : Transcendental ℚ (ω/(w*turn)) := by
  intro ha
  obtain ⟨d,m,h⟩ := exists_bounded ha
  obtain ⟨C,hC⟩ := period_bound L hw hg hh hω hn
  have he := hC (max d m) _ (h.mono (le_max_left ..) (le_max_right ..))
  rw [sub_self,norm_zero] at he
  exact (inv_pos.mpr (b_pos _)).not_gt he

end
end ZilberPink.Schneider.ExpPeriod

namespace ZilberPink.Schneider.ExpPeriod

open UpperHalfPlane ModularForm EisensteinSeries Legendre Legendre.CM RatioLog
noncomputable section

theorem normalized_lattice (τ : ℂ) (hτ : 0 < τ.im) (ha : IsAlgebraic ℚ (Delta.J τ + 768)) :
    ∃ (L : PeriodPair) (w : ℂ), L.ω₁ = 1 ∧ L.ω₂ = τ ∧ w ≠ 0 ∧ w^12 = ((Real.pi:ℂ)^12 * Node.disc τ)⁻¹ ∧
      IsAlgebraic ℚ (L.g₂ * w^4) ∧ IsAlgebraic ℚ (L.g₃ * w^6) := by
  let z : ℍ := ⟨τ,hτ⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := Node.disc_ne hτ
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (((Real.pi : ℂ)^12 * Node.disc τ)⁻¹) (by decide : 0 < 12)
  have hn : w ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 12 ≠ 0)] at hw
    exact (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hπ) hd)) hw.symm
  obtain ⟨he,hf⟩ := eisen_quotients τ hτ
  have hb : IsAlgebraic ℚ (Delta.J τ - 960) := by
    rw [show Delta.J τ - 960 = Delta.J τ + 768 - 1728 by ring]
    exact ha.sub (by simpa using isAlgebraic_nat (R:=ℚ) (A:=ℂ) 1728)
  refine ⟨normalizedPair z,w,rfl,rfl,hn,hw,?_,?_⟩
  · apply IsAlgebraic.of_pow (n:=3) (by decide)
    have ht : ((normalizedPair z).g₂ * w^4)^3 = (4/3:ℂ)^3 * (E₄ z^3 / Node.disc τ) := by
      rw [normalizedPair_g₂,mul_pow,← pow_mul w,show 4*3=12 by decide,hw]
      field_simp
    rw [ht,he]
    have hc : IsAlgebraic ℚ (4/3:ℂ) := by simpa using isAlgebraic_algebraMap (A:=ℂ) (4/3:ℚ)
    exact (hc.pow _).mul ha
  apply IsAlgebraic.of_pow (n:=2) (by decide)
  have ht : ((normalizedPair z).g₃ * w^6)^2 = (8/27:ℂ)^2 * (E₆ z^2 / Node.disc τ) := by
    rw [normalizedPair_g₃,mul_pow,← pow_mul w,show 6*2=12 by decide,hw]
    field_simp
  rw [ht,hf]
  have hc : IsAlgebraic ℚ (8/27:ℂ) := by simpa using isAlgebraic_algebraMap (A:=ℂ) (8/27:ℚ)
  exact (hc.pow _).mul hb

theorem exists_separated_root {τ : ℂ} (hτ : 0 < τ.im) (ha : IsAlgebraic ℚ (Delta.J τ+768)) :
    ∃ (γ : ℂ) (C : ℕ), (2*γ)^12 = Node.disc τ ∧
      ∀ k β, Bounded β k k → (b (C*k^216))⁻¹ < ‖β-γ‖ := by
  obtain ⟨L,w,he,_,hw,hs,hg,hh⟩ := normalized_lattice τ hτ ha
  have hu : (1:ℂ) ∈ L.lattice := he ▸ L.ω₁_mem_lattice
  obtain ⟨C,h⟩ := period_bound L hw hg hh hu one_ne_zero
  refine ⟨1/(w*turn),C,?_,h⟩
  have hI : Complex.I^12 = 1 := by
    rw [show 12=2*6 by decide,pow_mul,Complex.I_sq]
    norm_num
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd := Node.disc_ne hτ
  rw [turn,mul_pow,div_pow,mul_pow,mul_pow,mul_pow,hI,hs]
  field_simp

end
end ZilberPink.Schneider.ExpPeriod
