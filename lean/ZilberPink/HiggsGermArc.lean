import ZilberPink.FAArc
import ZilberPink.NCEnergy

/-!
# A local maximum for a holomorphic graded section

The first varying coefficient of the normalized section
is in the original layer. The opposite lifting contributes
another positive quadratic term, as in FAArc.
-/

namespace ZilberPink.Coordinates.HiggsGerm

open Set Matrix Filter SplitAnalytic FiniteMonodromy FixedPart
open scoped Topology
noncomputable section

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem component_of_step {B : Mat r} (hB : B.det ≠ 0) {u : Vec r} (hu : u ∈ step a B p) :
    hodgeComponent a B u p = u - (projector a B (p+1)).mulVec u := by
  rw [component_eq,projector_fixes _ _ hB _ hu]

private theorem projection_change {B : Mat r} (hb : Polarized w a Q B) (v : Vec r) {f k : Vec r}
    (hf : f ∈ step a B (p-1)) (hk : k ∈ step a B (w+1-p)) :
    energy w (p-1) Q (hodgeComponent a B f (p-1)) - energy w (p-1) Q v =
      (cross w (p-1) Q v (f-v)).re - energy w p Q (f-v) +
        energy w p Q ((projector a B p).mulVec (f-v+star (k-(-star v)))) := by
  have he : f-v+star (k-(-star v)) = f + star k := by rw [star_sub,star_neg,star_star]; abel
  rw [he,mulVec_add,projector_kills _ _ hb _ hk,add_zero,energy_component hb,sub_add_cancel,
    projector_fixes _ _ hb.basis _ hf,map_sub,Complex.sub_re,energy_neg_pred w p Q (f-v)]
  have ht := energy_sub w (p-1) Q f v
  have hu := energy_sub w (p-1) Q v v
  rw [sub_self,energy_zero] at hu
  linarith only [ht,hu]

theorem arc_constant {F H : ℂ → Mat r} (hF : ContinuousAt F 0) (h₀ : F 0 = H 0)
    (hflag : ∀ᶠ z in 𝓝 0, (F z).det ≠ 0 ∧ ∀ q, step a (F z) q = step a (H z) q)
    (hb : ∀ᶠ z in 𝓝 0, Polarized w a Q (H z)) {f k : ℂ → Vec r}
    (hf : AnalyticAt ℂ f 0) (hk : AnalyticAt ℂ k 0) (hk₀ : k 0 = -star (f 0))
    (hu : ∀ᶠ z in 𝓝 0, f z ∈ step a (H z) (p-1) ∧ f z - f 0 ∈ columnSpace (H 0) {i | a i < p})
    (hv : ∀ᶠ z in 𝓝 0, k z ∈ step a (H z) (w+1-p) ∧
      k z - k 0 ∈ columnSpace (H 0) {i | a i < w+1-p})
    (hdf : ∀ᶠ z in 𝓝 0, deriv f z ∈ step a (F z) (p-1))
    (hdk : ∀ᶠ z in 𝓝 0, deriv k z ∈ step a (F z) (w+1-p-1))
    (hm : ∀ᶠ z in 𝓝 0, energy w (p-1) Q (hodgeComponent a (H z) (f z) (p-1)) ≤ energy w (p-1) Q (f 0)) :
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
  let L := (cross w (p-1) Q (f 0)).toContinuousLinearMap
  apply no_strict_max ((L.analyticAt _).comp hf)
  filter_upwards [hpos,h₁,h₂,hm,hu,hv,hb] with z hpos h₁ h₂ hm hu hv hb hz
  have hh := projection_change hb (f 0) hu.1 hv.1
  rw [← hk₀,map_sub,Complex.sub_re,show f z - f 0 = _ from h₁,show k z - k 0 = _ from h₂,star_smul] at hh
  change (cross w (p-1) Q (f 0) (f z)).re < (cross w (p-1) Q (f 0) (f 0)).re
  linarith only [hm,hh,hpos hz]

end
end ZilberPink.Coordinates.HiggsGerm
