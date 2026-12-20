import ZilberPink.SpinSquareConic
import ZilberPink.SpinSquareSign
import ZilberPink.LegendreRadical

/-!
# Local holomorphic square roots of oriented conic sections
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open Filter
open scoped Topology

private theorem exists_sqrt {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ g x ≠ 0 ∧ ∀ t, g t^2 = f t := by
  let k := fun t => f t / f x
  have he : k x ∈ Complex.slitPlane := by simp [k,hn]
  have ha := Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds he)
  let g := fun t => Complex.sqrt (k t) * Complex.sqrt (f x)
  have hh (t) : g t^2 = f t := by
    simp only [g,mul_pow,Legendre.sqrt_sq,k,div_mul_cancel₀ _ hn]
  exact ⟨g,(ha.comp (hf.div analyticAt_const hn)).mul analyticAt_const,
    fun h => hn (by rw [←hh x,h,zero_pow (by decide)]),hh⟩

private theorem exists_upper_root {F : ℂ → Vec 3} {x : ℂ} (ha : ∀ i, AnalyticAt ℂ (fun t => F t i) x)
    (hu : 0 < (F x 1 / F x 2).im) (hc : ∀ᶠ t in 𝓝 x, quad (F t) = 0) :
    ∃ g : ℂ → Vec 2, AnalyticAt ℂ g x ∧ ∀ᶠ t in 𝓝 x, Upper (g t) ∧ sq (g t) = F t := by
  have hn : F x 2 ≠ 0 := by intro h;simp [h] at hu
  obtain ⟨u,hU,he,hs⟩ := exists_sqrt (ha 2) hn
  let g := fun t => ![F t 1 / u t,u t]
  have hg : AnalyticAt ℂ g x := by
    apply analyticAt_pi_iff.mpr
    intro i;fin_cases i
    · exact (ha 1).div hU he
    exact hU
  have hv := (Complex.continuous_im.continuousAt.comp ((ha 1).div (ha 2) hn).continuousAt).eventually
    (Ioi_mem_nhds hu)
  refine ⟨g,hg,?_⟩
  filter_upwards [hc,hU.continuousAt.eventually_ne he,hv] with t ht hn hp
  constructor
  · change 0 < (F t 1 / u t / u t).im
    rwa [div_div,←pow_two,hs]
  funext i;fin_cases i
  · change (F t 1 / u t)^2 = F t 0
    rw [div_pow,div_eq_iff (pow_ne_zero _ hn),hs]
    exact (sub_eq_zero.mp ht).symm
  · exact div_mul_cancel₀ _ hn
  exact hs t

theorem exists_root {F : ℂ → Vec 3} {x : ℂ} (ha : ∀ i, AnalyticAt ℂ (fun t => F t i) x)
    (hc : ∀ᶠ t in 𝓝 x, Conic (F t)) :
    ∃ (R : Square 2 ℤ) (g : ℂ → Vec 2), reversal R ∧ AnalyticAt ℂ g x ∧
      ∀ᶠ t in 𝓝 x, Upper (g t) ∧ sq (g t) = (cx (act R)).mulVec (F t) := by
  rcases lt_or_gt_of_ne hc.self_of_nhds.2.2 with h|h
  · let G := fun t => ![-F t 0,F t 1,-F t 2]
    have hb (i) : AnalyticAt ℂ (fun t => G t i) x := by
      fin_cases i
      · exact (ha 0).neg
      · exact ha 1
      exact (ha 2).neg
    have ht : 0 < (G x 1 / G x 2).im := by simpa [G,div_neg] using h
    have hq : ∀ᶠ t in 𝓝 x, quad (G t) = 0 := hc.mono fun t hh => by simpa [quad,G] using hh.1
    obtain ⟨g,hg,he⟩ := exists_upper_root hb ht hq
    exact ⟨flip,g,Or.inr rfl,hg,by simpa only [flip_vec] using he⟩
  obtain ⟨g,hg,he⟩ := exists_upper_root ha h (hc.mono fun _ hh => hh.1)
  exact ⟨1,g,Or.inl rfl,hg,by simpa only [act_one,cx_one,one_mulVec] using he⟩

end
end ZilberPink.Fuchsian.SpinSquare
