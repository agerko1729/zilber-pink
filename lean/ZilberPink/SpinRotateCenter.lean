import ZilberPink.SpinRotateGenerator
import ZilberPink.SpinRotateFixed

/-! An arbitrarily small real rotation has three consecutive powers with simple fixed lines. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Rotation

private theorem phase_ne (t : ℝ) (ht : t ≠ 0) (hd : 1 - speed t ≠ 0) : phase t ≠ 1 := by
  intro he
  have hu : speed t ≠ 0 := mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero) (by norm_num)
  apply hu
  unfold phase at he
  rw [div_eq_iff hd] at he
  linear_combination he / 2

private theorem phase_powers : ∀ᶠ t in 𝓝[≠] (0:ℝ),
    1 - speed t ≠ 0 ∧ phase t ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 3 → phase t ^ n ≠ 1 := by
  have hz : phase 0 = 1 := by simp [phase,speed]
  have hh : Continuous speed := by unfold speed; fun_prop
  have hd : 1 - speed 0 ≠ 0 := by simp [speed]
  have hp : ContinuousAt phase 0 := (continuousAt_const.add hh.continuousAt).div
    (continuousAt_const.sub hh.continuousAt) hd
  have h₁ : ∀ᶠ t in 𝓝 0, 1 - speed t ≠ 0 := (continuousAt_const.sub hh.continuousAt).eventually_ne hd
  have h₂ : ∀ᶠ t in 𝓝 0, phase t + 1 ≠ 0 := (hp.add continuousAt_const).eventually_ne (by norm_num [hz])
  have h₃ : ∀ᶠ t in 𝓝 0, phase t ^ 2 + phase t + 1 ≠ 0 :=
    (((hp.pow 2).add hp).add continuousAt_const).eventually_ne (by norm_num [hz])
  have h₀ : ∀ᶠ t in 𝓝 0, phase t ≠ 0 := hp.eventually_ne (by rw [hz]; exact one_ne_zero)
  filter_upwards [self_mem_nhdsWithin, (h₁.and (h₀.and (h₂.and h₃))).filter_mono nhdsWithin_le_nhds]
    with t ht hh
  obtain ⟨hd',hn,hq,hr⟩ := hh
  have he := phase_ne t ht hd'
  refine ⟨hd',hn,fun n hl hu => ?_⟩
  interval_cases n
  · simpa using he
  · intro h
    exact mul_ne_zero (sub_ne_zero.mpr he) hq (by linear_combination h)
  · intro h
    exact mul_ne_zero (sub_ne_zero.mpr he) hr (by linear_combination h)

def fixes (Q : Square 3 ℚ) (v : ℂ → Vec 3) (U : Set ℂ) : Set (Mat 3) :=
  {T | ∀ g : RationalChange 3, Isom Q g → g.l = T → Fix v U g}

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3} {x : ℂ} {v : ℂ → Vec 3}

theorem center (hB : Polarized 0 a Q B) (hs : Shape a) (hv : AnalyticAt ℂ v x) (hn : v x ≠ 0)
    (hp : v x ∈ piece a B 1) (hm : ∀ c : ℂ, deriv v x ≠ c • v x)
    (he : ∀ᶠ t in 𝓝 x, pairing Q (v t) (v t) = 0) {U : Set ℂ} (hU : U ∈ 𝓝 x)
    {L : Set (Mat 3)} (hL : L ∈ 𝓝 (1:Mat 3)) :
    ∃ t : ℝ, let X := generator a B t
      (1+X).det ≠ 0 ∧ (1-X).det ≠ 0 ∧ L ∈ 𝓝 (cayley X) ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 3 → fixes Q v U ∈ 𝓝 (cayley X ^ n) := by
  obtain ⟨J⟩ := exists_indices hB hs
  have hz : generator a B 0 = 0 := by simp [generator]
  have hX : Continuous (generator a B) := by unfold generator;fun_prop
  have h₁ : ∀ᶠ t in 𝓝 0, (1+generator a B t).det ≠ 0 :=
    (continuous_const.add hX).matrix_det.continuousAt.eventually_ne (by simp [hz])
  have h₂ : ∀ᶠ t in 𝓝 0, (1-generator a B t).det ≠ 0 :=
    (continuous_const.sub hX).matrix_det.continuousAt.eventually_ne (by simp [hz])
  have h₃ : ∀ᶠ t in 𝓝 0, L ∈ 𝓝 (cayley (generator a B t)) := by
    have ha := ((continuousAt_cayley h₂.self_of_nhds).comp hX.continuousAt).tendsto
    simp only [Function.comp_apply,hz,cayley_zero] at ha
    exact ha.eventually (eventually_eventually_nhds.mpr hL)
  obtain ⟨t,⟨hd,ht,hn'⟩,hplus,hminus,h₀⟩ := (phase_powers.and
    ((h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,hplus,hminus,h₀,fun n hl hu => ?_⟩
  exact near_fixed J hB hv hn hp hm he hU (pow_ne_zero _ ht) (hn' n hl hu)
    (fun u => (cayley_powers J hB.basis hminus hd n u).1)
    (fun u => (cayley_powers J hB.basis hminus hd n u).2)

end Rotation

end
end ZilberPink.Fuchsian.SpinSquare
