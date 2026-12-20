import ZilberPink.HeckeNullGraphs
import ZilberPink.HeckeNullDescent

/-!
# Rigidity of Hecke matches on a surface

If a dense family of rational graphs is carried to rational
graphs, one pair among the outputs and the second input
is related by a single rational fractional transformation.
The individual graphs can have unbounded determinants.
-/

namespace ZilberPink.Legendre.HeckeNull

open Set Function Filter HeckeDrive
open scoped Topology
noncomputable section
variable {U V : Set ℂ} {f g : ℂ × ℂ → ℂ} {P : Param} {H : Set Param}

def Fixed (U V : Set ℂ) (f g : ℂ × ℂ → ℂ) : Prop :=
  ∃ M, rational M ∧ det M ≠ 0 ∧ ∀ x ∈ U, ∀ y ∈ V, Relates M (f (x,y)) (g (x,y))

theorem Fixed.flip (h : Fixed U V f g) : Fixed U V g f :=
  let ⟨M,hm,hd,he⟩ := h
  ⟨reverse M,hm.reverse,(det_reverse M).symm ▸ hd,fun x hx y hy => (he x hx y hy).reverse⟩

def Driven (U V : Set ℂ) (f g : ℂ × ℂ → ℂ) (H : Set Param) : Prop :=
  ∀ p ∈ H, Drives U f g p ∧ MapsTo (run p) U V

theorem Driven.flip (h : Driven U V f g H) : Driven U V g f H :=
  fun p hp => ⟨(h p hp).1.flip,(h p hp).2⟩

theorem Driven.fixed_of_linked (h : Driven U V f g H) (ho : IsOpen U) (hc : IsPreconnected U)
    (hu : ∀ z ∈ U, 0 < z.im) (hf : AnalyticOnNhd ℂ f (U ×ˢ V)) (hl : Linked U V f g)
    (hp : P ∈ H) (hv : Varies U (along f P)) : Fixed U V f g := by
  obtain ⟨M,hm,he⟩ := hl
  obtain ⟨⟨_,_,N,hr,hn,he'⟩,ht⟩ := h P hp
  have hh : Parallel N M := hv.parallel (g := along g P) ho hc (analytic_along hf hu ht) hm he'
    (fun x hx => he x hx _ (ht hx))
  exact ⟨N,hr,hn,fun x hx y hy => hh.relates (he x hx y hy)⟩

theorem Driven.fixed_of_linear (h : Driven U V f g H) (ho : IsOpen U) (hc : IsPreconnected U)
    (hu : ∀ z ∈ U, 0 < z.im) (hf : AnalyticOnNhd ℂ f (U ×ˢ V))
    (hp : P ∈ interior (closure H)) (hv : Varies (U ×ˢ V) f)
    (hl : Linked U V Prod.fst f) (hr : Linked U V Prod.snd g) : Fixed U V Prod.snd g := by
  obtain ⟨M,hm,he⟩ := hl
  obtain ⟨N,hn,he'⟩ := hr
  have hn' : det (reverse M) ≠ 0 := (det_reverse M).symm ▸ hm
  have hh (p : Param) (hp' : p ∈ H) : Rational p ∧ RatLine (sandwich N (reverse M) p) := by
    obtain ⟨⟨ht,ht',B,hb,hb',hb''⟩,hk⟩ := h _ hp'
    have hd : det (sandwich N (reverse M) p) ≠ 0 := by
      rw [sandwich,det_mul,det_mul,det_param]
      exact mul_ne_zero hn (mul_ne_zero (by exact_mod_cast ht'.ne') hn')
    have hw : Varies U (along f p) := by
      obtain ⟨⟨x,u⟩,⟨hx,hu'⟩,⟨y,v⟩,⟨hy,hv'⟩,hw⟩ := hv
      have hh (x) (hx : x ∈ U) (u) (hu' : u ∈ V) : along f p x = f (x,u) :=
        ((he _ hx _ (hk hx)).eq_eval hm).trans ((he _ hx _ hu').eq_eval hm).symm
      exact ⟨x,hx,y,hy,by rw [hh _ hx _ hu',hh _ hy _ hv'];exact hw⟩
    refine ⟨ht,B,hb,hb',hw.parallel (g := along g p) ho hc (analytic_along hf hu hk) hd hb'' ?_⟩
    intro x hx
    exact (he' _ hx _ (hk hx)).mul ((relates_param p (hu _ hx)).mul (he _ hx _ (hk hx)).reverse)
  obtain ⟨A,ha,hd,hr⟩ := descend hn hn' hp hh
  exact ⟨A,ha,hd,fun x hx y hy => hr.relates (he' x hx y hy)⟩

theorem Driven.fixed_of_separated (h : Driven U V f g H) (h' : Condition U V f g)
    (ho : IsOpen U) (hv : IsOpen V) (hc : IsPreconnected U) (hd : IsPreconnected V)
    (hu : ∀ z ∈ U, 0 < z.im) (hf : AnalyticOnNhd ℂ f (U ×ˢ V)) (hg : AnalyticOnNhd ℂ g (U ×ˢ V))
    (hp : P ∈ interior (closure H)) (h₁ : Varies (U ×ˢ V) f) (h₂ : Varies (U ×ˢ V) g)
    (hs : Separated U V f g) : Fixed U V Prod.snd g := by
  have hl := h'.linear_left hs ho hv hc hd hf hg h₁ h₂
  have hr := h'.flip.swap.linear_left ⟨hs.2,hs.1⟩ hv ho hd hc (analytic_swap hg) (analytic_swap hf) h₂.swap h₁.swap
  exact h.fixed_of_linear ho hc hu hf hp h₁ hl hr.swap

theorem Driven.rigid (h : Driven U V f g H) (ho : IsOpen U) (hv : IsOpen V) (hc : IsPreconnected U)
    (hd : Convex ℝ V) (hu : ∀ z ∈ U, 0 < z.im) (hf : AnalyticOnNhd ℂ f (U ×ˢ V)) (hg : AnalyticOnNhd ℂ g (U ×ˢ V))
    (hp : P ∈ interior (closure H)) (h₀ : MapsTo (run P) U V) :
    Fixed U V f g ∨ Fixed U V Prod.snd f ∨ Fixed U V Prod.snd g := by
  by_cases h₁ : Varies (U ×ˢ V) f
  · obtain ⟨p,hp',hw⟩ := h₁.on_graph hf ho hv hd hu hp h₀
    have h₂ := ((h p hp').1.varies hw).of_graph (h p hp').2
    by_cases hl : Linked U V f g
    · exact .inl (h.fixed_of_linked ho hc hu hf hl hp' hw)
    have he := extends_condition hf hg hv hd hu (interior_mono (closure_mono (fun p hp' => (h p hp').1)) hp) h₀
    rcases he.separated ho hv hc hd.isPreconnected hf hg h₁ h₂ hl with hs | hs
    · exact .inr (.inr (h.fixed_of_separated he ho hv hc hd.isPreconnected hu hf hg hp h₁ h₂ hs))
    exact .inr (.inl (h.flip.fixed_of_separated he.flip ho hv hc hd.isPreconnected hu hg hf hp h₂ h₁ hs))
  have h₂ : ¬ Varies (U ×ˢ V) g := by
    intro hk
    obtain ⟨p,hp',hw⟩ := hk.on_graph hg ho hv hd hu hp h₀
    exact h₁ (((h p hp').1.flip.varies hw).of_graph (h p hp').2)
  obtain ⟨p,hp'⟩ := (mem_closure_iff_frequently.mp (interior_subset hp)).exists
  obtain ⟨⟨_,_,M,hm,hm',he⟩,ht⟩ := h _ hp'
  refine .inl ⟨M,hm,hm',fun x hx y hy => ?_⟩
  have hj : (x,y) ∈ U ×ˢ V := ⟨hx,hy⟩
  have hk : (x,run p x) ∈ U ×ˢ V := ⟨hx,ht hx⟩
  rw [agrees h₁ hj hk,agrees h₂ hj hk]
  exact he _ hx

end
end ZilberPink.Legendre.HeckeNull
