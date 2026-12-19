import ZilberPink.FAEnergy
import ZilberPink.FAFirstTerm

/-!
# Maximum principle for horizontal filtration projections

Both opposed steps have normalized holomorphic sections
before conjugation. If either section varies, the positive
quadratic error forces a strict local maximum of the real
part of a holomorphic function.
-/

namespace ZilberPink.Coordinates.FixedPart

open Set Matrix Filter SplitAnalytic FiniteMonodromy
open scoped Topology

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem no_strict_max {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hm : ∀ᶠ z in 𝓝 0, z ≠ 0 → (f z).re < (f 0).re) : False := by
  have hx : IsLocalMax (norm ∘ Complex.exp ∘ f) 0 := hm.mono fun z hz => by
    by_cases h : z = 0
    · rw [h]
    simp only [Function.comp_apply, Complex.norm_exp]
    exact (Real.exp_lt_exp.mpr (hz h)).le
  have he := Complex.norm_eventually_eq_of_isLocalMax
    ((analyticAt_cexp.comp hf).eventually_analyticAt.mono fun _ h => h.differentiableAt) hx
  obtain ⟨z, ⟨hz, he⟩, hn⟩ := exists_nonzero (hm.and he)
  simp only [Function.comp_apply, Complex.norm_exp] at he
  exact (Real.exp_lt_exp.mpr (hz hn)).ne he

theorem arc_constant {F H : ℂ → Mat r} (hF : ContinuousAt F 0) (h₀ : F 0 = H 0)
    (hflag : ∀ᶠ z in 𝓝 0, (F z).det ≠ 0 ∧ ∀ q, step a (F z) q = step a (H z) q)
    (hb : ∀ᶠ z in 𝓝 0, Polarized w a Q (H z)) (v : Vec r) {f k : ℂ → Vec r}
    (hf : AnalyticAt ℂ f 0) (hk : AnalyticAt ℂ k 0)
    (hf₀ : f 0 = (projector a (H 0) p).mulVec v)
    (hk₀ : k 0 = (projector a (H 0) (w + 1 - p)).mulVec (star v))
    (hu : ∀ᶠ z in 𝓝 0, f z ∈ step a (H z) p ∧ f z - f 0 ∈ columnSpace (H 0) {i | a i < p})
    (hv : ∀ᶠ z in 𝓝 0, k z ∈ step a (H z) (w + 1 - p) ∧
      k z - k 0 ∈ columnSpace (H 0) {i | a i < w + 1 - p})
    (hdf : ∀ᶠ z in 𝓝 0, deriv f z ∈ step a (F z) (p - 1))
    (hdk : ∀ᶠ z in 𝓝 0, deriv k z ∈ step a (F z) (w + 1 - p - 1))
    (hm : ∀ᶠ z in 𝓝 0, energy w p Q ((projector a (H z) p).mulVec v) ≤ energy w p Q (f 0)) :
    ∀ᶠ z in 𝓝 0, f z = f 0 ∧ k z = k 0 := by
  by_contra hc
  let s := fun z => (f z - f 0, k z - k 0)
  have hs : AnalyticAt ℂ s 0 := (hf.sub analyticAt_const).prod (hk.sub analyticAt_const)
  obtain ⟨n, g, hg, hg₀, he⟩ := hs.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (by
    intro he
    apply hc
    exact he.mono fun _ h => ⟨sub_eq_zero.mp (congrArg Prod.fst h), sub_eq_zero.mp (congrArg Prod.snd h)⟩)
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro h
    have hh := he.self_of_nhds
    rw [h, pow_zero, one_smul] at hh
    exact hg₀ (by simp [← hh, s])
  have he' : ∀ᶠ z in 𝓝 0, s z = z ^ n • g z := by simpa only [sub_zero] using he
  let G := fun z => (g z).1
  let K := fun z => (g z).2
  have hG : AnalyticAt ℂ G 0 := analyticAt_fst.comp hg
  have hK : AnalyticAt ℂ K 0 := analyticAt_snd.comp hg
  have h₁ : (fun z => f z - f 0) =ᶠ[𝓝 0] fun z => z ^ n • G z := he'.mono fun _ h => congrArg Prod.fst h
  have h₂ : (fun z => k z - k 0) =ᶠ[𝓝 0] fun z => z ^ n • K z := he'.mono fun _ h => congrArg Prod.snd h
  have hB := hb.self_of_nhds
  have hd := hflag.self_of_nhds.1
  have ha := first_term hn hG h₁ hF hd (h₀.symm ▸ hu.mono fun _ h => h.2) hdf
  have hc := first_term hn hK h₂ hF hd (h₀.symm ▸ hv.mono fun _ h => h.2) hdk
  rw [h₀] at ha hc
  have hc' : star (K 0) ∈ piece a (H 0) p := by
    simpa only [show w - (w + 1 - p - 1) = p by omega] using hB.realForm _ _ hc
  have hne : G 0 ≠ 0 ∨ star (K 0) ≠ 0 := by
    by_contra h
    push Not at h
    exact hg₀ (Prod.ext h.1 (star_eq_zero.mp h.2))
  have hpos := positive_error (k := fun z => star (K z)) n (continuousAt_projector hF hflag hb p)
    rfl hB hG.continuousAt hK.continuousAt.star ha hc' hne
  let L := (cross w p Q v).toContinuousLinearMap
  apply no_strict_max ((L.analyticAt _).comp hf)
  filter_upwards [hpos, h₁, h₂, hm, hu, hv, hb] with z hpos h₁ h₂ hm hu hv hb hz
  have hh := energy_change hB hb v hu.1 hv.1 (hf₀ ▸ hu.2)
  dsimp only at hh
  rw [← hf₀, ← hk₀, map_sub, Complex.sub_re, show f z - f 0 = _ from h₁,
    show k z - k 0 = _ from h₂, star_smul] at hh
  change (cross w p Q v (f z)).re < (cross w p Q v (f 0)).re
  linarith only [hh, hm, hpos hz]

end ZilberPink.Coordinates.FixedPart
