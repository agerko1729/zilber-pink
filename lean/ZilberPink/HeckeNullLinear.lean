import ZilberPink.HeckeNullSeparate

/-!
# Linearization of separated Hecke branches

A graph of arbitrarily small nonzero slope tests a
single-variable branch against the derivative of the other.
-/

namespace ZilberPink.Legendre.HeckeNull

open Set Function Filter
open scoped Topology
noncomputable section
variable {U V : Set ℂ} {f g : ℂ × ℂ → ℂ}

theorem cross_affine (x y : Quad) (a b : ℂ) :
    cross x (fun i => a * (y i - b)) = a^2 * cross x y := by unfold cross;ring

theorem Varies.deriv_ne {f : ℂ → ℂ} (h : Varies U f) (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) : ∃ z ∈ U, deriv f z ≠ 0 := by
  by_contra! he
  obtain ⟨x,hx,y,hy,hn⟩ := h
  exact hn (ho.is_const_of_deriv_eq_zero hc hf.differentiableOn he hx hy)

private theorem scaled_limit {g : ℂ → ℂ} {v : ℂ} (hg : AnalyticAt ℂ g v) (w : ℂ) :
    Tendsto (fun t : ℂ => t⁻¹ * (g (v + t * w) - g v)) (𝓝[≠] 0) (𝓝 (deriv g v * w)) := by
  have ht : HasDerivAt (fun t : ℂ => v+t*w) w 0 := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0 : ℂ)).mul_const w).const_add v
  have hh : HasDerivAt g (deriv g v) (v+0*w) := by simpa using hg.differentiableAt.hasDerivAt
  simpa only [Function.comp_apply,zero_add,zero_mul,add_zero,smul_eq_mul] using (hh.comp 0 ht).tendsto_slope_zero

theorem scaled_cross {f g : ℂ → ℂ} (h : Condition U V (f ∘ Prod.fst) (g ∘ Prod.snd))
    (hv : IsOpen V) {v : ℂ} (hv' : v ∈ V) (hg : AnalyticAt ℂ g v) (hd : deriv g v ≠ 0)
    (x : Quad) (hx : ∀ i, x i ∈ U) : cross x (f ∘ x) = 0 := by
  let y (t : ℂ) (i : Fin 4) := v+t*x i
  let G (t : ℂ) (i : Fin 4) := t⁻¹*(g (y t i)-g v)
  have hc : Continuous (cross (f ∘ x)) := by unfold cross;fun_prop
  have hl : Tendsto G (𝓝[≠] 0) (𝓝 (fun i => deriv g v * x i)) :=
    tendsto_pi_nhds.mpr (fun i => scaled_limit hg (x i))
  have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), cross (f ∘ x) (G t) = 0 := by
    have hV (i) : ∀ᶠ t in 𝓝 (0:ℂ), y t i ∈ V := by
      have hh : Continuous (fun t => y t i) := by unfold y;fun_prop
      exact hh.continuousAt.eventually (hv.mem_nhds (show y 0 i ∈ V by simpa [y] using hv'))
    filter_upwards [(eventually_all.mpr hV).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
    have hh : cross (f ∘ x) (g ∘ y t) = 0 := h x (y t) ![t,v,0,1] hx ht
      (by simpa [det] using hn) (by intro i;simp [Relates,denom,y,add_comm])
    change cross (f ∘ x) (fun i => t⁻¹ * ((g ∘ y t) i - g v)) = 0
    rw [cross_affine,hh,mul_zero]
  have hh : cross (f ∘ x) (fun i => deriv g v * x i) = 0 :=
    isClosed_singleton.mem_of_tendsto ((hc.tendsto _).comp hl) he
  have hh' := cross_affine (f ∘ x) x (deriv g v) 0
  simp only [sub_zero,hh] at hh'
  rw [cross_swap,(mul_eq_zero.mp hh'.symm).resolve_left (pow_ne_zero _ hd),neg_zero]

theorem Condition.linear_left (h : Condition U V f g) (hs : Separated U V f g)
    (ho : IsOpen U) (hv : IsOpen V) (hc : IsPreconnected U) (hd : IsPreconnected V)
    (hf : AnalyticOnNhd ℂ f (U ×ˢ V)) (hg : AnalyticOnNhd ℂ g (U ×ˢ V))
    (h₁ : Varies (U ×ˢ V) f) (h₂ : Varies (U ×ˢ V) g) : Linked U V Prod.fst f := by
  obtain ⟨⟨u,v⟩,⟨hu',hv'⟩,_⟩ := show Varies (U ×ˢ V) f from h₁
  let F := fun t => f (t,v)
  let G := fun t => g (u,t)
  have hf' : Varies U F := hs.1.varies hv' h₁.swap
  have hg' : Varies V G := hs.2.varies hu' h₂
  have he (x) (hx : x ∈ U) (y) (hy : y ∈ V) : f (x,y) = F x := agrees (hs.1 x hx) hy hv'
  have he' (x) (hx : x ∈ U) (y) (hy : y ∈ V) : g (x,y) = G y := agrees (hs.2 y hy) hx hu'
  have ht : Condition U V (F ∘ Prod.fst) (G ∘ Prod.snd) := by
    intro x y M hx hy hM hr
    have hk := h x y M hx hy hM hr
    simp only [he _ (hx _) _ (hy _), he' _ (hx _) _ (hy _)] at hk
    exact hk
  obtain ⟨w,hw,hn⟩ := hg'.deriv_ne hv hd (vertical hg hu')
  obtain ⟨a,ha,b,hb,c,hc',hD,_⟩ := hf'.triple hf' ho hc (horizontal hf hv') (horizontal hf hv')
  have hD' : Distinct a b c := ⟨fun e => hD.1 (congrArg F e), fun e => hD.2.1 (congrArg F e),fun e => hD.2.2 (congrArg F e)⟩
  obtain ⟨M,hm,hr⟩ := interpolate hD' hD
  refine ⟨M,hm,fun x hx y hy => ?_⟩
  rw [he x hx y hy]
  apply hr
  exact scaled_cross ht hv hw (vertical hg hu' w hw) hn ![a,b,c,x] (by intro i;fin_cases i <;> assumption)

end
end ZilberPink.Legendre.HeckeNull
