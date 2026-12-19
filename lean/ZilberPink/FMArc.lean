import ZilberPink.FMForm
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Leading horizontal directions and the maximum modulus principle

A horizontal holomorphic vector with fixed projection onto
the central filtration step has its first varying term in
the adjacent lower layer. The opposite sign on that layer
gives a strict local maximum of the polarized energy.
-/

namespace ZilberPink.Coordinates.FiniteMonodromy

open Set Filter
open scoped Topology

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem continuous_inv {B : Mat r} (hd : B.det ≠ 0) :
    ContinuousAt (fun A : Mat r => A⁻¹) B := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hd

private theorem continuous_mv (i : Fin r) : Continuous (fun v : Mat r × Vec r => v.1.mulVec v.2 i) := by
  have h : Continuous (fun v : Mat r × Vec r => v.1.mulVec v.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact (continuous_apply i).comp h

private theorem continuous_coordinates {X : Type*} [TopologicalSpace X] {x : X}
    {F : X → Mat r} {u : X → Vec r} (hF : ContinuousAt F x) (hd : (F x).det ≠ 0)
    (hu : ContinuousAt u x) (i : Fin r) : ContinuousAt (fun y => (F y)⁻¹.mulVec (u y) i) x := by
  let invB : Mat r → Mat r := fun A => A⁻¹
  let k : Mat r × Vec r → ℂ := fun b => b.1.mulVec b.2 i
  let g := fun y => (invB (F y), u y)
  have hi : ContinuousAt invB (F x) := continuous_inv hd
  have hj : ContinuousAt (invB ∘ F) x := hi.comp hF
  have ht : ContinuousAt g x := hj.prodMk hu
  have hk : ContinuousAt k (g x) := (continuous_mv i).continuousAt
  change ContinuousAt (k ∘ g) x
  exact hk.comp ht

/-- Membership of a varying vector in the specified columns
is closed at any invertible frame. -/
theorem eventually_columns {X : Type*} [TopologicalSpace X] {x : X}
    {F : X → Mat r} {u : X → Vec r} (hF : ContinuousAt F x) (hd : (F x).det ≠ 0)
    (hu : ContinuousAt u x) (S : Set (Fin r)) :
    ∀ᶠ y in 𝓝 x, u y ∈ columnSpace (F y) S → u x ∈ columnSpace (F x) S := by
  by_cases hv : u x ∈ columnSpace (F x) S
  · exact Eventually.of_forall fun _ _ => hv
  rw [mem_columns hd] at hv
  push Not at hv
  obtain ⟨i, hi, hn⟩ := hv
  have hc := continuous_coordinates hF hd hu i
  filter_upwards [hc.eventually_ne hn, (continuous_id.matrix_det.continuousAt.comp hF).eventually_ne hd]
    with y hy hd' ht
  exact (hy ((mem_columns hd' _ _).mp ht i hi)).elim

private theorem columns_of_smul {B : Mat r} {S : Set (Fin r)} {u : Vec r} {c : ℂ}
    (hc : c ≠ 0) (h : c • u ∈ columnSpace B S) : u ∈ columnSpace B S := by
  simpa only [inv_smul_smul₀ hc] using columns_smul h c⁻¹

private theorem leading_derivative {f g : ℂ → Vec r} {n : ℕ} (hn : 0 < n) (hg : AnalyticAt ℂ g 0)
    (he : (fun z => f z - f 0) =ᶠ[𝓝 0] fun z => z ^ n • g z) :
    ∀ᶠ z in 𝓝 0, deriv f z = z ^ (n - 1) • (z • deriv g z + (n : ℂ) • g z) := by
  filter_upwards [he.eventuallyEq_nhds, hg.eventually_analyticAt] with z he hg
  have h := ((hasDerivAt_pow n z).smul hg.differentiableAt.hasDerivAt).congr_of_eventuallyEq he
  have hd : deriv f z = z ^ n • deriv g z + ((n : ℂ) * z ^ (n - 1)) • g z := by
    simpa only [sub_add_cancel] using (h.add_const (f 0)).deriv
  rw [hd, smul_add, smul_smul, smul_smul, mul_comm (n : ℂ), ← pow_succ, Nat.sub_add_cancel hn]

private theorem exists_ne {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 0, P z) : ∃ z, P z ∧ z ≠ 0 := by
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  exact ((h.filter_mono nhdsWithin_le_nhds).and hn).exists

private theorem leading_piece {F : ℂ → Mat r} {f g : ℂ → Vec r} {n : ℕ} (hn : 0 < n)
    (hg : AnalyticAt ℂ g 0) (he : (fun z => f z - f 0) =ᶠ[𝓝 0] fun z => z ^ n • g z)
    (hF : ContinuousAt F 0) (hd : (F 0).det ≠ 0)
    (hl : ∀ᶠ z in 𝓝 0, f z - f 0 ∈ columnSpace (F 0) {i | a i < p})
    (ht : ∀ᶠ z in 𝓝 0, deriv f z ∈ step a (F z) (p - 1)) : g 0 ∈ piece a (F 0) (p - 1) := by
  let v := fun z : ℂ => z • deriv g z + (n : ℂ) • g z
  have hv : ContinuousAt v 0 :=
    (continuousAt_id.smul hg.deriv.continuousAt).add (continuousAt_const.smul hg.continuousAt)
  have h₁ := eventually_columns hF hd hv {i | p - 1 ≤ a i}
  have h₂ := eventually_columns (F := fun _ : ℂ => F 0) continuousAt_const hd hg.continuousAt {i | a i < p}
  obtain ⟨z, ⟨hd', ht, h₁⟩, hz⟩ := exists_ne ((leading_derivative hn hg he).and (ht.and h₁))
  rw [hd'] at ht
  have h₃ := h₁ (columns_of_smul (pow_ne_zero _ hz) ht)
  simp only [v, zero_smul, zero_add] at h₃
  have hu := columns_of_smul (Nat.cast_ne_zero.mpr hn.ne') h₃
  obtain ⟨z, ⟨he, hl, h₂⟩, hz⟩ := exists_ne (he.and (hl.and h₂))
  change f z - f 0 = z ^ n • g z at he
  rw [he] at hl
  have hk := h₂ (columns_of_smul (pow_ne_zero _ hz) hl)
  apply (mem_columns hd _ _).mpr
  intro i hi
  change a i ≠ p - 1 at hi
  by_cases hh : a i < p
  · exact (mem_columns hd _ _).mp hu i (show ¬ p - 1 ≤ a i by omega)
  exact (mem_columns hd _ _).mp hk i hh

theorem arc_stationary {F : ℂ → Mat r} {f : ℂ → Vec r} (hf : AnalyticAt ℂ f 0)
    (hF : ContinuousAt F 0) (hB : Polarized w a Q (F 0)) (hv : f 0 ∈ piece a (F 0) p)
    (hl : ∀ᶠ z in 𝓝 0, f z - f 0 ∈ columnSpace (F 0) {i | a i < p})
    (ht : ∀ᶠ z in 𝓝 0, deriv f z ∈ step a (F z) (p - 1))
    {L : Vec r →L[ℂ] ℂ} {m : ℝ} (hm : 0 < m)
    (hb : ∀ᶠ z in 𝓝 0, ‖L (f z)‖ ^ 2 ≤ m * energy w p Q (f z))
    (heq : ‖L (f 0)‖ ^ 2 = m * energy w p Q (f 0)) : ∀ᶠ z in 𝓝 0, f z = f 0 := by
  by_contra hc
  have ha : AnalyticAt ℂ (fun z => f z - f 0) 0 := hf.sub analyticAt_const
  obtain ⟨n, g, hg, hg₀, he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (by simpa only [sub_eq_zero] using hc)
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro h
    have := he.self_of_nhds
    rw [sub_self, h, pow_zero, one_smul] at this
    exact hg₀ this.symm
  have he' : (fun z => f z - f 0) =ᶠ[𝓝 0] fun z => z ^ n • g z := by
    simpa only [sub_zero] using he
  have hi := energy_pred hB (leading_piece hn hg he' hF hB.basis hl ht) hg₀
  have hn' : ∀ᶠ z in 𝓝 0, energy w p Q (g z) < 0 :=
    (continuous_energy.continuousAt.comp hg.continuousAt).eventually_lt continuousAt_const hi
  have hs : ∀ᶠ z in 𝓝 0, z ≠ 0 → ‖L (f z)‖ < ‖L (f 0)‖ := by
    filter_upwards [hn', he', hl, hb] with z hneg he hl hb hz
    have hd := energy_add hB hv (u := f z - f 0) fun j hj =>
      (mem_columns hB.basis _ _).mp hl j (by change ¬ a j < p; omega)
    rw [add_sub_cancel, show f z - f 0 = _ from he, energy_smul] at hd
    have ht := mul_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr (pow_ne_zero n hz))) hneg
    have hh : energy w p Q (f z) < energy w p Q (f 0) := by linarith
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (hb.trans_lt ((mul_lt_mul_of_pos_left hh hm).trans_eq heq.symm))
  have hx : IsLocalMax (norm ∘ L ∘ f) 0 := hs.mono fun z hz => by
    by_cases h : z = 0
    · rw [h]
    exact (hz h).le
  have he := Complex.norm_eventually_eq_of_isLocalMax
    (((L.analyticAt _).comp hf).eventually_analyticAt.mono fun _ h => h.differentiableAt) hx
  obtain ⟨z, ⟨hz, he⟩, hn⟩ := exists_ne (hs.and he)
  exact (hz hn).ne he

end ZilberPink.Coordinates.FiniteMonodromy
