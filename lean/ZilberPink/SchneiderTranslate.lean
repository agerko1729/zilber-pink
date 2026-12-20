import ZilberPink.SchneiderPeriods
import ZilberPink.SchneiderCurve

/-!
# Local polynomial relations force commensurability of period lattices
-/

namespace ZilberPink.Schneider

open Function Filter Set
open scoped Topology
noncomputable section

open Legendre.AtInfinity
namespace Curve

variable (D : Curve) {β u v : ℂ}

private theorem regular_add {u a : ℂ} (hu : u ∉ D.L.lattice) (ha : a ∈ D.L.lattice) :
    u+a ∉ D.L.lattice := by
  intro h
  apply hu
  simpa using D.L.lattice.sub_mem h ha

private theorem translate_all {P : Bivar} (hβ : β ≠ 0) (hu : u ∉ D.L.lattice) (hv : v ∉ D.L.lattice)
    (h : ∀ᶠ z in 𝓝 (0:ℂ), value P (D.line u 1 z) (D.line v β z) = 0)
    {a : ℂ} (ha : a ∈ D.L.lattice) (h' : v+β*a ∉ D.L.lattice) :
    value P (D.xFn u) (D.xFn (v+β*a)) = 0 := by
  let S := (fun z : ℂ => u+1*z) ⁻¹' (D.L.lattice : Set ℂ) ∪ (fun z : ℂ => v+β*z) ⁻¹' (D.L.lattice : Set ℂ)
  have hi (b : ℂ) (γ : ℂ) (hγ : γ ≠ 0) : Injective (fun z => b+γ*z) :=
    fun _ _ h => mul_left_cancel₀ hγ (add_left_cancel h)
  have hs : S.Countable := ((countable_lattice _).preimage (hi _ _ one_ne_zero)).union
    ((countable_lattice _).preimage (hi _ _ hβ))
  have hz : (0:ℂ) ∈ Sᶜ := by simpa [S] using And.intro hu hv
  have ha' : a ∈ Sᶜ := by simpa [S] using And.intro (D.regular_add hu ha) h'
  have hc : IsPreconnected Sᶜ := (hs.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hf : AnalyticOnNhd ℂ (fun z => value P (D.line u 1 z) (D.line v β z)) Sᶜ :=
    fun z h => analyticAt_value (D.line_analytic (fun hh => h (.inl hh)))
      (D.line_analytic (fun hh => h (.inr hh))) P
  have he := hf.eqOn_of_preconnected_of_eventuallyEq (g:=fun _ => 0) (fun _ _ => analyticAt_const) hc hz h ha'
  simpa only [line,one_mul,D.x_add _ ha] using he

theorem no_relation {P : Bivar} (hβ : β.im ≠ 0) (hu : u ∉ D.L.lattice) (hv : v ∉ D.L.lattice)
    (he : value (partialY P) (D.xFn u) (D.xFn v) * D.yFn v ≠ 0) :
    ¬ ∀ᶠ z in 𝓝 (0:ℂ), value P (D.line u 1 z) (D.line v β z) = 0 := by
  intro h
  have hp : β ≠ 0 := by intro h; simp [h] at hβ
  let f := fun z => value P (D.xFn u) (D.line v 1 z)
  have h₀ : f 0 = 0 := by simpa only [f,line_zero] using h.self_of_nhds
  have hf : HasDerivAt f ((value (partialY P) (D.xFn u) (D.xFn v)*D.yFn v)/D.w) 0 := by
    have h' := hasDerivAt_value (hasDerivAt_const (0:ℂ) (D.xFn u))
      (D.line_deriv (u:=v) (β:=1) (z:=0) (by simpa using hv)) P
    simpa only [line_zero,mul_zero,add_zero,zero_add,one_div,div_eq_mul_inv,one_mul,mul_assoc] using h'
  have ht : ∀ᶠ w in 𝓝 (0:ℂ), f w = 0 → w = 0 := by
    have hn := eventually_nhdsWithin_iff.mp (hf.eventually_ne (c:=f 0) (div_ne_zero he D.hw))
    exact hn.mono fun w hw hz => by by_contra ht; exact hw ht (hz.trans h₀.symm)
  have hs : ∀ᶠ w in 𝓝 (0:ℂ), v+w ∉ D.L.lattice := by
    have he : Tendsto (fun w : ℂ => v+w) (𝓝 0) (𝓝 v) := by simpa using (continuousAt_const.add continuousAt_id : ContinuousAt (fun w : ℂ => v+w) 0).tendsto
    exact he.eventually (D.L.isClosed_lattice.isOpen_compl.mem_nhds hv)
  apply D.nonCM
  refine quadratic_of_commensurable D.L D.first _ hβ fun a ha => discrete_mod_periods D.L _ ?_
  filter_upwards [ht,hs] with w ht hs n t hT he
  have hA : (n:ℂ)*a ∈ D.L.lattice := by simpa [nsmul_eq_mul] using D.L.lattice.nsmul_mem ha n
  have h' : v+β*((n:ℂ)*a) = (v+w)+t := by rw [he]; ring
  have hx := D.translate_all hp hu hv h hA (h'.symm ▸ D.regular_add hs hT)
  rw [h',D.x_add _ hT] at hx
  exact ht (by simpa only [f,line,one_mul] using hx)

end Curve
end
end ZilberPink.Schneider
