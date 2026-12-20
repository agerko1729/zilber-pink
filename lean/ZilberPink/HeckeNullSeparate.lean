import ZilberPink.HeckeNullVaries

/-!
# Separation of variables on a two-dimensional Hecke branch
-/

namespace ZilberPink.Legendre.HeckeNull

open Set Function Filter
open scoped Topology
noncomputable section
variable {U V : Set ℂ} {f g : ℂ × ℂ → ℂ}

def RightOnly (U V : Set ℂ) (g : ℂ × ℂ → ℂ) : Prop :=
  ∀ v ∈ V, ¬ Varies U (fun x => g (x,v))

def Separated (U V : Set ℂ) (f g : ℂ × ℂ → ℂ) : Prop :=
  RightOnly V U (f ∘ Prod.swap) ∧ RightOnly U V g

theorem RightOnly.varies {z : ℂ} (hz : z ∈ U) (h : RightOnly U V f) (hv : Varies (U ×ˢ V) f) :
    Varies V (fun t => f (z,t)) := by
  obtain ⟨⟨x,u⟩,⟨hx,hu⟩,⟨y,v⟩,⟨hy,hv⟩,hn⟩ := hv
  exact ⟨u,hu,v,hv,fun he => hn ((agrees (h u hu) hx hz).trans (he.trans (agrees (h v hv) hz hy)))⟩

theorem Varies.swap (h : Varies (U ×ˢ V) f) : Varies (V ×ˢ U) (f ∘ Prod.swap) := by
  obtain ⟨x,hx,y,hy,hn⟩ := h
  exact ⟨x.swap,⟨hx.2,hx.1⟩,y.swap,⟨hy.2,hy.1⟩,hn⟩

theorem Linked.swap (h : Linked U V f g) : Linked V U (f ∘ Prod.swap) (g ∘ Prod.swap) :=
  let ⟨M,hd,he⟩ := h
  ⟨M,hd,fun _ hx _ hy => he _ hy _ hx⟩

theorem Linked.flip (h : Linked U V f g) : Linked U V g f :=
  let ⟨M,hd,he⟩ := h
  ⟨reverse M,(det_reverse M).symm ▸ hd,fun x hx y hy => (he x hx y hy).reverse⟩

theorem Condition.rightOnly (h : Condition U V f g) (ho : IsOpen U) (hv : IsOpen V)
    (hc : IsPreconnected U) (hd : IsPreconnected V)
    (hf : AnalyticOnNhd ℂ f (U ×ˢ V)) (hg : AnalyticOnNhd ℂ g (U ×ˢ V))
    (hl : ¬ Linked U V f g) (hr : ¬ RightOnly U V f) : RightOnly U V g := by
  unfold RightOnly at hr
  push Not at hr
  obtain ⟨v,hv',a,ha,b,hb,hn⟩ := hr
  have he : ∀ᶠ t in 𝓝 v, ¬ Varies U (fun x => g (x,t)) := by
    have hh := ((vertical hf ha _ hv').sub (vertical hf hb _ hv')).continuousAt.eventually_ne
      (sub_ne_zero.mpr hn)
    filter_upwards [hv.mem_nhds hv',hh] with t ht ht' hs
    exact hl (h.linked ho hv hc hf hg ht ⟨a,ha,b,hb,sub_ne_zero.mp ht'⟩ hs)
  rintro t ht ⟨x,hx,y,hy,hn⟩
  exact hn ((vertical hg hx).eqOn_of_preconnected_of_eventuallyEq (vertical hg hy) hd hv'
    (he.mono fun _ h' => agrees h' hx hy) ht)

theorem Condition.separated (h : Condition U V f g) (ho : IsOpen U) (hv : IsOpen V)
    (hc : IsPreconnected U) (hd : IsPreconnected V)
    (hf : AnalyticOnNhd ℂ f (U ×ˢ V)) (hg : AnalyticOnNhd ℂ g (U ×ˢ V))
    (h₁ : Varies (U ×ˢ V) f) (h₂ : Varies (U ×ˢ V) g) (hl : ¬ Linked U V f g) :
    Separated U V f g ∨ Separated U V g f := by
  obtain ⟨x,hx,_⟩ := show Varies (U ×ˢ V) f from h₁
  by_cases he : RightOnly U V f
  · refine .inr ⟨h.swap.rightOnly hv ho hd hc (analytic_swap hf) (analytic_swap hg) (fun h' => hl h'.swap) ?_,he⟩
    exact fun h' => h' _ hx.1 (he.varies hx.1 h₁)
  have hr := h.rightOnly ho hv hc hd hf hg hl he
  refine .inl ⟨h.flip.swap.rightOnly hv ho hd hc (analytic_swap hg) (analytic_swap hf)
    (fun h' => hl h'.swap.flip) ?_,hr⟩
  exact fun h' => h' _ hx.1 (hr.varies hx.1 h₂)

end
end ZilberPink.Legendre.HeckeNull
