import ZilberPink.FAArc
import ZilberPink.FASection
import ZilberPink.NCEnergy
import ZilberPink.ACBMaximum

/-!
# Harmonic support for each signed projection energy

As in FAArc, the first nonconstant variation of the
opposed sections contributes positive quadratic error.
This also gives a harmonic minorant touching the energy
at the center, for any complex input vector.
-/

namespace ZilberPink.Coordinates.FixedPart

open Matrix Filter Set SplitAnalytic FiniteMonodromy PuncturedLine
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem arc_support {F H : ℂ → Mat r} (hF : ContinuousAt F 0) (h₀ : F 0 = H 0)
    (hflag : ∀ᶠ z in 𝓝 0, (F z).det ≠ 0 ∧ ∀ q, step a (F z) q = step a (H z) q)
    (hb : ∀ᶠ z in 𝓝 0, Polarized w a Q (H z)) (v : Vec r) {f k : ℂ → Vec r}
    (hf : AnalyticAt ℂ f 0) (hk : AnalyticAt ℂ k 0)
    (hf₀ : f 0 = (projector a (H 0) p).mulVec v)
    (hk₀ : k 0 = (projector a (H 0) (w + 1 - p)).mulVec (star v))
    (hu : ∀ᶠ z in 𝓝 0, f z ∈ step a (H z) p ∧ f z - f 0 ∈ columnSpace (H 0) {i | a i < p})
    (hv : ∀ᶠ z in 𝓝 0, k z ∈ step a (H z) (w + 1 - p) ∧
      k z - k 0 ∈ columnSpace (H 0) {i | a i < w + 1 - p})
    (hdf : ∀ᶠ z in 𝓝 0, deriv f z ∈ step a (F z) (p - 1))
    (hdk : ∀ᶠ z in 𝓝 0, deriv k z ∈ step a (F z) (w + 1 - p - 1)) :
    ∀ᶠ z in 𝓝 0, (cross w p Q v (f z - f 0)).re ≤
      energy w p Q ((projector a (H z) p).mulVec v) - energy w p Q (f 0) := by
  by_cases hc : ∀ᶠ z in 𝓝 0, f z = f 0 ∧ k z = k 0
  · filter_upwards [hc,hu,hv,hb] with z he hu hv hB
    have hh := energy_change hb.self_of_nhds hB v hu.1 hv.1 (hf₀ ▸ hu.2)
    dsimp only at hh
    rw [← hf₀, ← hk₀, he.1, he.2] at hh
    simp only [sub_self, energy_zero, star_zero, add_zero, mulVec_zero, sub_zero] at hh
    simp only [he.1, sub_self]
    exact hh.ge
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
  filter_upwards [hpos, h₁, h₂, hu, hv, hb] with z hpos h₁ h₂ hu hv hb
  by_cases hz : z = 0
  · simp [hz, hf₀]
  have hh := energy_change hB hb v hu.1 hv.1 (hf₀ ▸ hu.2)
  dsimp only at hh
  rw [← hf₀, ← hk₀, show f z - f 0 = _ from h₁,
    show k z - k 0 = _ from h₂, star_smul] at hh
  rw [show f z - f 0 = _ from h₁]
  linarith only [hh, hpos hz]

def HarmonicSupport (u : ℂ → ℝ) (x : ℂ) : Prop :=
  ∃ b : ℂ → ℂ, AnalyticAt ℂ b x ∧ b x = 0 ∧ ∀ᶠ y in 𝓝 x, (b y).re ≤ u y - u x

theorem HarmonicSupport.maximum {u : ℂ → ℝ} {x : ℂ} (h : HarmonicSupport u x) : MaximumGerm u x := by
  obtain ⟨b,hb,h₀,he⟩ := h
  intro c hc hm
  have hh : IsLocalMax (norm ∘ Complex.exp ∘ (b + c)) x := by
    filter_upwards [he,hm] with z hz h
    simp only [Function.comp_apply, Pi.add_apply, Complex.norm_exp, Real.exp_le_exp, h₀, zero_add, Complex.add_re]
    change u z + (c z).re ≤ u x + (c x).re at h
    linarith only [hz,h]
  have heq := Complex.norm_eventually_eq_of_isLocalMax
    ((analyticAt_cexp.comp (hb.add hc)).eventually_analyticAt.mono fun _ h => h.differentiableAt) hh
  filter_upwards [heq,he,hm] with z heq hz h
  simp only [Function.comp_apply, Pi.add_apply, Complex.norm_exp, h₀, zero_add, Complex.add_re] at heq
  change u z + (c z).re ≤ u x + (c x).re at h
  linarith only [hz,h,Real.exp_injective heq]

theorem HarmonicSupport.add {u v : ℂ → ℝ} {x : ℂ} (hu : HarmonicSupport u x) (hv : HarmonicSupport v x) :
    HarmonicSupport (u+v) x := by
  obtain ⟨b,hb,h₀,he⟩ := hu
  obtain ⟨c,hc,h₁,hf⟩ := hv
  refine ⟨b+c,hb.add hc,by simp [h₀,h₁],?_⟩
  filter_upwards [he,hf] with z he hf
  simp only [Pi.add_apply,Complex.add_re]
  linarith only [he,hf]

theorem projection_support {d : ℕ} {F H : Vec d → Mat r} (h : HorizontalFrame a H F) (h₀ : F 0 = H 0)
    (ht : ∀ᶠ t in 𝓝 0, HorizontalFrame a (fun u => H (t + u)) (fun u => F (t + u)))
    (hb : ∀ᶠ t in 𝓝 0, Polarized w a Q (H t)) (v : Vec r) (b : Vec d) (p : ℤ) :
    HarmonicSupport (fun z => energy w p Q ((projector a (H (z • b)) p).mulVec v)) 0 := by
  obtain ⟨f,hf,hf₀,hu,hdf⟩ := exists_section h h₀ ht (projection_mem a (H 0) p v)
  obtain ⟨k,hk,hk₀,hv,hdk⟩ := exists_section h h₀ ht (projection_mem a (H 0) (w + 1 - p) (star v))
  have hF : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (h.analytic i)
  let l := fun z : ℂ => z • b
  have hl : AnalyticAt ℂ l 0 := analyticAt_id.smul analyticAt_const
  have hl₀ : l 0 = 0 := zero_smul _ _
  have ht' : Tendsto l (𝓝 0) (𝓝 0) := by simpa only [hl₀] using hl.continuousAt.tendsto
  have he : ∀ᶠ z in 𝓝 0, (cross w p Q v ((f ∘ l) z - (f ∘ l) 0)).re ≤
      energy w p Q ((projector a ((H ∘ l) z) p).mulVec v) - energy w p Q ((f ∘ l) 0) := by
    refine arc_support (hF.comp_of_eq hl hl₀).continuousAt ?_
      (ht'.eventually h.flags) (ht'.eventually hb) v
      (hf.comp_of_eq hl hl₀) (hk.comp_of_eq hl hl₀) ?_ ?_ ?_ ?_ (hdf b) (hdk b)
    · simpa only [Function.comp_apply, hl₀] using h₀
    · simpa only [Function.comp_apply, hl₀] using hf₀
    · simpa only [Function.comp_apply, hl₀] using hk₀
    · simp only [Function.comp_apply, hl₀]
      exact ht'.eventually hu
    simp only [Function.comp_apply, hl₀]
    exact ht'.eventually hv
  let L := (cross w p Q v).toContinuousLinearMap
  refine ⟨fun z => L (f (l z) - f 0), (L.analyticAt _).comp ((hf.comp_of_eq hl hl₀).sub analyticAt_const),
    by simp [hl₀], ?_⟩
  change ∀ᶠ z : ℂ in 𝓝 0, (cross w p Q v (f (l z) - f 0)).re ≤
    energy w p Q ((projector a (H (l z)) p).mulVec v) - energy w p Q ((projector a (H (l 0)) p).mulVec v)
  simpa only [Function.comp_apply, hl₀, hf₀] using he

end ZilberPink.Coordinates.FixedPart
