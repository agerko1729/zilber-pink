import ZilberPink.FMArc
import ZilberPink.FAContinuous

/-!
# The two leading terms of opposed filtration sections
-/

namespace ZilberPink.Coordinates.FixedPart

open Set Matrix Filter SplitAnalytic FiniteMonodromy
open scoped Topology

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem exists_nonzero {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 0, P z) : ∃ z, P z ∧ z ≠ 0 := by
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  exact ((h.filter_mono nhdsWithin_le_nhds).and hn).exists

private theorem columns_limit {F : ℂ → Mat r} {g : ℂ → Vec r} {n : ℕ} {S : Set (Fin r)}
    (hF : ContinuousAt F 0) (hd : (F 0).det ≠ 0) (hg : ContinuousAt g 0)
    (he : ∀ᶠ z in 𝓝 0, z ^ n • g z ∈ columnSpace (F z) S) : g 0 ∈ columnSpace (F 0) S := by
  obtain ⟨z, ⟨hz, he⟩, hn⟩ := exists_nonzero (he.and (eventually_columns hF hd hg S))
  exact he (by simpa only [inv_smul_smul₀ (pow_ne_zero _ hn)] using columns_smul hz (z ^ n)⁻¹)

/-- Both sections use the same order, so one of their leading
coefficients may vanish. -/
theorem first_term {F : ℂ → Mat r} {f g : ℂ → Vec r} {n : ℕ} (hn : 0 < n)
    (hg : AnalyticAt ℂ g 0) (he : (fun z => f z - f 0) =ᶠ[𝓝 0] fun z => z ^ n • g z)
    (hF : ContinuousAt F 0) (hd : (F 0).det ≠ 0)
    (hl : ∀ᶠ z in 𝓝 0, f z - f 0 ∈ columnSpace (F 0) {i | a i < p})
    (ht : ∀ᶠ z in 𝓝 0, deriv f z ∈ step a (F z) (p - 1)) : g 0 ∈ piece a (F 0) (p - 1) := by
  have hk : g 0 ∈ columnSpace (F 0) {i | a i < p} :=
    columns_limit (F := fun _ => F 0) continuousAt_const hd hg.continuousAt
      ((hl.and he).mono fun z h => (show f z - f 0 = z ^ n • g z from h.2) ▸ h.1)
  let v := fun z : ℂ => z • deriv g z + (n : ℂ) • g z
  have hv : ContinuousAt v 0 :=
    (continuousAt_id.smul hg.deriv.continuousAt).add (continuousAt_const.smul hg.continuousAt)
  have hu : v 0 ∈ step a (F 0) (p - 1) := by
    apply columns_limit (n := n - 1) hF hd hv
    filter_upwards [he.eventuallyEq_nhds, hg.eventually_analyticAt, ht] with z he hg ht
    have h := ((hasDerivAt_pow n z).smul hg.differentiableAt.hasDerivAt).congr_of_eventuallyEq he
    have h' : deriv f z = z ^ n • deriv g z + ((n : ℂ) * z ^ (n - 1)) • g z := by
      simpa only [sub_add_cancel] using (h.add_const (f 0)).deriv
    rw [show v z = _ + _ from rfl, smul_add, smul_smul, smul_smul,
      mul_comm _ (n : ℂ), ← pow_succ, Nat.sub_add_cancel hn, ← h']
    exact ht
  simp only [v, zero_smul, zero_add] at hu
  have hz := columns_smul hu (n : ℂ)⁻¹
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')] at hz
  apply (mem_columns hd _ _).mpr
  intro i hi
  change a i ≠ p - 1 at hi
  by_cases h : a i < p
  · exact (mem_columns hd _ _).mp hz i (show ¬ p - 1 ≤ a i by omega)
  exact (mem_columns hd _ _).mp hk i h

/-- The quadratic error has positive leading sign uniformly in
the relative phase of the holomorphic and conjugate sections. -/
theorem positive_error {P : ℂ → Mat r} {B : Mat r} {g k : ℂ → Vec r} (n : ℕ)
    (hP : ContinuousAt P 0) (hp : P 0 = projector a B p) (hB : Polarized w a Q B)
    (hg : ContinuousAt g 0) (hk : ContinuousAt k 0) (hu : g 0 ∈ piece a B (p - 1))
    (hv : k 0 ∈ piece a B p) (he : g 0 ≠ 0 ∨ k 0 ≠ 0) :
    ∀ᶠ z in 𝓝 0, z ≠ 0 → energy w p Q (z ^ n • g z) <
      energy w p Q ((P z).mulVec (z ^ n • g z + star (z ^ n) • k z)) := by
  have hlt : energy w p Q (g 0) < energy w p Q (k 0) := by
    by_cases hx : g 0 = 0
    · rw [hx, energy_zero]
      exact hB.positive _ _ hv (he.resolve_left (not_not.mpr hx))
    have hn := energy_pred hB hu hx
    by_cases hy : k 0 = 0
    · rwa [hy, energy_zero]
    exact hn.trans (hB.positive _ _ hv hy)
  have h : ∀ᶠ z in 𝓝 0, ∀ c ∈ Metric.sphere (0 : ℂ) 1, energy w p Q (g z) <
      energy w p Q ((P z).mulVec (g z + c • k z)) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro c hc
    have ht : ‖c‖ = 1 := by simpa using hc
    have hs : ContinuousAt (fun t : ℂ × ℂ => g t.1) (0, c) := hg.comp_of_eq continuousAt_fst rfl
    have hu' : ContinuousAt (fun t : ℂ × ℂ => k t.1) (0, c) := hk.comp_of_eq continuousAt_fst rfl
    have hv' : ContinuousAt (fun t : ℂ × ℂ => P t.1) (0, c) := hP.comp_of_eq continuousAt_fst rfl
    have hd := continuousAt_mulVec hv' (hs.add (continuousAt_snd.smul hu'))
    have hm : Continuous (energy w p Q) := continuous_energy
    apply (hm.continuousAt.comp hs).eventually_lt (hm.continuousAt.comp hd)
    change energy w p Q (g 0) < energy w p Q ((P 0).mulVec (g 0 + c • k 0))
    rw [hp, mulVec_add, mulVec_smul, project_piece hB.basis hu, project_piece hB.basis hv,
      above, if_neg (by omega : ¬ p ≤ p - 1), above, if_pos le_rfl, zero_smul, one_smul, zero_add,
      energy_smul, ht, one_pow, one_mul]
    exact hlt
  filter_upwards [h] with z h hz
  let c := star (z ^ n) / z ^ n
  have hn := pow_ne_zero n hz
  have ht : c ∈ Metric.sphere (0 : ℂ) 1 := by
    simp only [Metric.mem_sphere, dist_zero_right, c, norm_div, norm_star,
      div_self (norm_ne_zero_iff.mpr hn)]
  have he' : z ^ n • g z + star (z ^ n) • k z = z ^ n • (g z + c • k z) := by
    rw [smul_add, smul_smul, show z ^ n * c = star (z ^ n) from mul_div_cancel₀ _ hn]
  rw [he', mulVec_smul, energy_smul, energy_smul]
  exact mul_lt_mul_of_pos_left (h c ht) (sq_pos_of_pos (norm_pos_iff.mpr hn))

end ZilberPink.Coordinates.FixedPart
