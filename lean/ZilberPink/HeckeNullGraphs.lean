import ZilberPink.HeckeNullLinear
import ZilberPink.HeckeNullParallel

/-!
# Detecting ordinary variation on a rational graph
-/

namespace ZilberPink.Legendre.HeckeNull

open Set Function Filter HeckeDrive
open scoped Topology
noncomputable section
variable {U V : Set ℂ} {f g : ℂ × ℂ → ℂ} {P : Param} {H : Set Param}

theorem relates_param (P : Param) {z : ℂ} (hz : 0 < z.im) : Relates (param P) z (run P z) := by
  rw [←eval_param _ hz]
  exact div_mul_cancel₀ _ (by rw [denom_param];exact HeckeDrive.den_ne P hz)

theorem analytic_run (P : Param) {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ (run P) z :=
  analyticAt_const.add ((analyticAt_const.mul analyticAt_id).div
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (HeckeDrive.den_ne _ hz))

def along (f : ℂ × ℂ → ℂ) (P : Param) := fun z => f (z,run P z)

theorem analytic_along (hf : AnalyticOnNhd ℂ f (U ×ˢ V)) (hu : ∀ z ∈ U, 0 < z.im) (h : MapsTo (run P) U V) :
    AnalyticOnNhd ℂ (along f P) U := fun z hz => (hf _ ⟨hz,h hz⟩).comp (analyticAt_id.prod (analytic_run P (hu z hz)))

theorem Varies.on_graph (hf : Varies (U ×ˢ V) f) (ha : AnalyticOnNhd ℂ f (U ×ˢ V))
    (ho : IsOpen U) (hv : IsOpen V) (hc : Convex ℝ V) (hu : ∀ z ∈ U, 0 < z.im)
    (hp : P ∈ interior (closure H)) (h₀ : MapsTo (run P) U V) : ∃ p ∈ H, Varies U (along f p) := by
  by_contra! he
  have hh (x y z w : ℂ) (hx : x ∈ U) (hy : y ∈ V) (hz : z ∈ U) (hw : w ∈ V) (hn : x ≠ z) :
      f (x,y) = f (z,w) := by
    let t : Quad := ![x,z,x,z]
    have ht (i) : t i ∈ U := by fin_cases i <;> assumption
    let D : Quad → ℂ := fun A => f (x,eval A x) - f (z,eval A z)
    have hD : AnalyticOnNhd ℂ D (locus V t) := by
      intro A hA
      have h (i) : AnalyticAt ℂ (fun B => f (t i,eval B (t i))) A :=
        (ha _ ⟨ht i,(hA i).2⟩).comp (analyticAt_const.prod (eval_analytic _ (hA i).1))
      exact (h 0).sub (h 1)
    let a := (y-w)/(x-z)
    let M : Quad := ![a,y-a*x,0,1]
    have hd (u) : denom M u = 1 := by simp [denom,M]
    have h₁ : eval M x = y := by simp [eval,hd,M]
    have h₂ : eval M z = w := by
      have h : a*(x-z) = y-w := div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
      rw [eval,hd,div_one]
      change a*z+(y-a*x) = w
      linear_combination -h
    have hj : M ∈ locus V t := by
      intro i
      rw [hd]
      refine ⟨one_ne_zero,?_⟩
      fin_cases i <;> simp [t,h₁,h₂,hy,hw]
    have hk (A B : Quad) (h : ∀ i, eval A (t i) = eval B (t i)) : D A = D B :=
      congrArg₂ (fun u v => f (x,u)-f (z,v)) (h 0) (h 1)
    have hr (p : Param) (h : p ∈ H) : D (param p) = 0 := by
      simp only [D,eval_param _ (hu _ hx),eval_param _ (hu _ hz),sub_eq_zero]
      exact agrees (he p h) hx hz
    simpa only [D,h₁,h₂,sub_eq_zero] using continue_values (fun i => hu _ (ht i)) hv hc hD hk hr hp (fun i => h₀ (ht i)) hj
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,⟨z,w⟩,⟨hz,hw⟩,hn⟩ := hf
  by_cases h : x = z
  · subst z
    have ht : ∀ᶠ u in 𝓝[≠] x, u ∈ U := nhdsWithin_le_nhds (ho.mem_nhds hx)
    obtain ⟨t,ht,ht'⟩ := (ht.and (show ∀ᶠ u in 𝓝[≠] x, u ≠ x from self_mem_nhdsWithin)).exists
    exact hn ((hh _ _ _ _ hx hy ht hy ht'.symm).trans (hh _ _ _ _ ht hy hx hw ht'))
  exact hn (hh _ _ _ _ hx hy hz hw h)

theorem Drives.flip (h : Drives U f g P) : Drives U g f P := by
  obtain ⟨hp,hp',M,hm,hd,he⟩ := h
  exact ⟨hp,hp',reverse M,hm.reverse,(det_reverse M).symm ▸ hd,fun x hx => (he x hx).reverse⟩

theorem Drives.varies (h : Drives U f g P) (hf : Varies U (along f P)) : Varies U (along g P) := by
  obtain ⟨_,_,M,_,hd,he⟩ := h
  obtain ⟨x,hx,y,hy,hn⟩ := hf
  exact ⟨x,hx,y,hy,(he x hx).ne hd (he y hy) hn⟩

theorem Varies.of_graph (hf : Varies U (along f P)) (hu : MapsTo (run P) U V) : Varies (U ×ˢ V) f := by
  obtain ⟨x,hx,y,hy,hn⟩ := hf
  exact ⟨(x,run P x),⟨hx,hu hx⟩,(y,run P y),⟨hy,hu hy⟩,hn⟩

theorem Varies.parallel {f g : ℂ → ℂ} {M N : Quad} (hf : Varies U f)
    (ho : IsOpen U) (hc : IsPreconnected U) (ha : AnalyticOnNhd ℂ f U) (hn : det N ≠ 0)
    (h : ∀ x ∈ U, Relates M (f x) (g x)) (k : ∀ x ∈ U, Relates N (f x) (g x)) : Parallel M N := by
  obtain ⟨a,ha',b,hb,c,hc',hd,_⟩ := hf.triple hf ho hc ha ha
  have he (z) (hz : z ∈ U) := (k z hz).reverse.mul (h z hz)
  exact parallel_of_fixed hn hd (he _ ha') (he _ hb) (he _ hc')

end
end ZilberPink.Legendre.HeckeNull
