import ZilberPink.HeckeNullCollapse

/-!
# Variability of the functions in a four-point identity
-/

namespace ZilberPink.Legendre.HeckeNull

open Set Function Filter
open scoped Topology
noncomputable section
variable {U V : Set ℂ} {f g : ℂ × ℂ → ℂ}

def Varies {α : Type*} (U : Set α) (f : α → ℂ) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, f x ≠ f y

theorem agrees {α : Type*} {U : Set α} {f : α → ℂ} (h : ¬ Varies U f)
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) : f x = f y :=
  Classical.byContradiction fun he => h ⟨x,hx,y,hy,he⟩

theorem Varies.avoid {f : ℂ → ℂ} (h : Varies U f) (hc : IsPreconnected U)
    (ha : AnalyticOnNhd ℂ f U) {x : ℂ} (hx : x ∈ U) (c : ℂ) :
    ∀ᶠ y in 𝓝[≠] x, f y ≠ c := by
  rcases (ha _ hx).eventually_eq_or_eventually_ne (show AnalyticAt ℂ (fun _ : ℂ => c) x from analyticAt_const) with he | he
  · have hk := ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const) hc hx he
    obtain ⟨a,ha,b,hb,hn⟩ := h
    exact (hn ((hk ha).trans (hk hb).symm)).elim
  · exact he

theorem Varies.triple {f g : ℂ → ℂ} (h : Varies U f) (k : Varies U g)
    (ho : IsOpen U) (hc : IsPreconnected U) (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, Distinct (f a) (f b) (f c) ∧ Distinct (g a) (g b) (g c) := by
  obtain ⟨a,ha,_⟩ := show Varies U f from h
  have hs : ∀ᶠ t in 𝓝[≠] a, t ∈ U := nhdsWithin_le_nhds (ho.mem_nhds ha)
  have hh (z) := (h.avoid hc hf ha (f z)).and (k.avoid hc hg ha (g z))
  obtain ⟨b,hb,hb₁,hb₂⟩ := (hs.and (hh a)).exists
  obtain ⟨c,hc',⟨hc₁,hc₂⟩,hc₃,hc₄⟩ := (hs.and ((hh a).and (hh b))).exists
  exact ⟨a,ha,b,hb,c,hc',⟨hb₁.symm,hc₁.symm,hc₃.symm⟩,hb₂.symm,hc₂.symm,hc₄.symm⟩

def Linked (U V : Set ℂ) (f g : ℂ × ℂ → ℂ) : Prop :=
  ∃ M : Quad, det M ≠ 0 ∧ ∀ x ∈ U, ∀ y ∈ V, Relates M (f (x,y)) (g (x,y))

theorem horizontal (hf : AnalyticOnNhd ℂ f (U ×ˢ V)) {v : ℂ} (hv : v ∈ V) :
    AnalyticOnNhd ℂ (fun x => f (x,v)) U :=
  fun _ hx => (hf _ ⟨hx,hv⟩).comp (analyticAt_id.prod analyticAt_const)

theorem vertical (hf : AnalyticOnNhd ℂ f (U ×ˢ V)) {x : ℂ} (hx : x ∈ U) :
    AnalyticOnNhd ℂ (fun v => f (x,v)) V :=
  fun _ hv => (hf _ ⟨hx,hv⟩).comp (analyticAt_const.prod analyticAt_id)

theorem analytic_swap (hf : AnalyticOnNhd ℂ f (U ×ˢ V)) :
    AnalyticOnNhd ℂ (f ∘ Prod.swap) (V ×ˢ U) :=
  fun _ hx => (hf _ ⟨hx.2,hx.1⟩).comp (analyticAt_snd.prod analyticAt_fst)

theorem Condition.linked (h : Condition U V f g) (ho : IsOpen U) (hv : IsOpen V) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f (U ×ˢ V)) (hg : AnalyticOnNhd ℂ g (U ×ˢ V)) {v : ℂ} (hx : v ∈ V)
    (h₁ : Varies U (fun x => f (x,v))) (h₂ : Varies U (fun x => g (x,v))) : Linked U V f g := by
  obtain ⟨a,ha,b,hb,c,hc',h₃,h₄⟩ := h₁.triple h₂ ho hc (horizontal hf hx) (horizontal hg hx)
  obtain ⟨M,hd,hr⟩ := interpolate h₃ h₄
  refine ⟨M,hd,fun z hz t ht => ?_⟩
  have hs : ∀ᶠ x in 𝓝[≠] z, x ∈ U := nhdsWithin_le_nhds (ho.mem_nhds hz)
  have hh (w : ℂ) : ∀ᶠ x in 𝓝[≠] z, w ≠ x :=
    (h₁.avoid hc (horizontal hf hx) hz (f (w,v))).mono fun _ hn he => hn (by rw [he])
  have hk : ∀ᶠ x in 𝓝[≠] z, Relates M (f (x,t)) (g (x,t)) := by
    filter_upwards [hs,hh a,hh b,hh c] with x hU hax hbx hcx
    apply hr
    have he := h.collapse hv hf hg (x := ![a,b,c,x]) (by intro i;fin_cases i <;> assumption)
      (by intro i hi;fin_cases i <;> first | assumption | exact (hi rfl).elim) hx ht
    exact he
  have hf' := (horizontal hf ht z hz).continuousAt
  have hg' := (horizontal hg ht z hz).continuousAt
  have hl : ContinuousAt (fun x => g (x,t) * denom M (f (x,t)) - (M 0*f (x,t)+M 1)) z := by
    exact (hg'.mul ((continuousAt_const.mul hf').add continuousAt_const)).sub ((continuousAt_const.mul hf').add continuousAt_const)
  exact sub_eq_zero.mp (isClosed_singleton.mem_of_tendsto (hl.mono_left nhdsWithin_le_nhds) (hk.mono fun _ he => sub_eq_zero.mpr he))

end
end ZilberPink.Legendre.HeckeNull
