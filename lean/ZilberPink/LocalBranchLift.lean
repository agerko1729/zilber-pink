import ZilberPink.RegularGerm

/-!
# One local inverse for increments at all regular centers

Choosing the smallest available displacement makes a single function
agree with the implicit analytic inverse near each regular center.
-/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Function Filter Metric
open scoped Topology
noncomputable section

variable {d k : ℕ} (φ : Vec d → Vec k) (δ : Vec k →L[ℂ] Vec d)

def increment (t : Vec d × Vec k) := (t.1,φ (t.1+δ t.2)-φ t.1)

def shift (t : Vec d × Vec k) : Vec d :=
  let u := Classical.epsilon (fun u => increment φ δ u = t ∧ ∀ v, increment φ δ v = t → ‖u.2‖ ≤ ‖v.2‖)
  u.1 + δ u.2

theorem inverse {x : Vec d} (hφ : AnalyticAt ℂ φ x) (hi : Injective ((fderiv ℂ φ x).comp δ)) :
    ∃ L : Vec d × Vec k → Vec d × Vec k, AnalyticAt ℂ L (x,0) ∧ L (x,0) = (x,0) ∧
      (∀ᶠ t in 𝓝 (x,0), L (increment φ δ t) = t) ∧ ∀ᶠ t in 𝓝 (x,0), increment φ δ (L t) = t := by
  let P := ContinuousLinearMap.fst ℂ (Vec d) (Vec k)
  let S := P + δ.comp (ContinuousLinearMap.snd ℂ (Vec d) (Vec k))
  let D := fderiv ℂ φ x
  let E := P.prod (D.comp S - D.comp P)
  have hs : S (x,0) = x := by change x + δ 0 = x; simp
  have hJ : AnalyticAt ℂ (increment φ δ) (x,0) :=
    (P.analyticAt _).prod ((hφ.comp_of_eq (S.analyticAt _) hs).sub (hφ.comp_of_eq (P.analyticAt _) rfl))
  have he : Injective E.toLinearMap := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    rintro ⟨u,v⟩ hv
    have hu : u = 0 := congrArg Prod.fst hv
    have hm : D (u+δ v) - D u = 0 := congrArg Prod.snd hv
    rw [map_add,add_sub_cancel_left] at hm
    exact Prod.ext hu (hi (hm.trans (map_zero (D.comp δ)).symm))
  let e := (LinearEquiv.ofBijective E.toLinearMap ⟨he,LinearMap.surjective_of_injective he⟩).toContinuousLinearEquiv
  have h : HasStrictFDerivAt (increment φ δ) e.toContinuousLinearMap (x,0) := by
    have hd : HasStrictFDerivAt φ D (S (x,0)) := by rw [hs]; exact hφ.hasStrictFDerivAt
    exact P.hasStrictFDerivAt.prodMk ((hd.comp _ S.hasStrictFDerivAt).sub (hφ.hasStrictFDerivAt.comp _ P.hasStrictFDerivAt))
  let L := h.localInverse (increment φ δ) e (x,0)
  have hx : increment φ δ (x,0) = (x,0) := by simp [increment]
  have hL : AnalyticAt ℂ L (increment φ δ (x,0)) :=
    (h.toOpenPartialHomeomorph _).analyticAt_symm' h.mem_toOpenPartialHomeomorph_source hJ h.hasFDerivAt.fderiv
  have ht := h.localInverse_apply_image
  rw [hx] at ht
  exact ⟨L,hx ▸ hL,ht,h.eventually_left_inverse,hx ▸ h.eventually_right_inverse⟩

theorem regular_shift {x : Vec d} (hφ : AnalyticAt ℂ φ x) (hi : Injective ((fderiv ℂ φ x).comp δ)) :
    AnalyticAt ℂ (shift φ δ) (x,0) ∧ shift φ δ (x,0) = x ∧
      ∀ᶠ t in 𝓝 (x,0), φ (shift φ δ t) = φ t.1 + t.2 := by
  obtain ⟨L,ha,h₀,hl,hr⟩ := inverse φ δ hφ hi
  obtain ⟨r,hr',hu⟩ := Metric.mem_nhds_iff.mp hl
  have hL : ∀ᶠ t in 𝓝 (x,0), L t ∈ ball (x,0) r :=
    ha.continuousAt.eventually (h₀.symm ▸ ball_mem_nhds _ hr')
  have hh : shift φ δ =ᶠ[𝓝 (x,0)] fun t => (L t).1 + δ (L t).2 := by
    filter_upwards [hr,hL] with t ht hb
    have he (v) (hv : increment φ δ v = t) (hn : ‖v.2‖ ≤ ‖(L t).2‖) : v = L t := by
      have hf := congrArg Prod.fst (hv.trans ht.symm)
      change v.1 = (L t).1 at hf
      have hv' : v ∈ ball (x,0) r := by
        simp only [mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff] at hb ⊢
        exact ⟨hf.symm ▸ hb.1,hn.trans_lt hb.2⟩
      exact (hu hv').symm.trans (congrArg L hv)
    let P := fun u => increment φ δ u = t ∧ ∀ v, increment φ δ v = t → ‖u.2‖ ≤ ‖v.2‖
    have hp : P (L t) := ⟨ht,fun v hv => by
      by_contra! hn
      exact hn.ne (congrArg (fun y => ‖y.2‖) (he _ hv hn.le))⟩
    have hg := Classical.epsilon_spec (show ∃ u, P u from ⟨_,hp⟩)
    change (Classical.epsilon P).1 + δ (Classical.epsilon P).2 = _
    rw [he _ hg.1 (hg.2 _ ht)]
  have h₁ := (analyticAt_fst.comp ha).add ((δ.analyticAt _).comp (analyticAt_snd.comp ha))
  refine ⟨h₁.congr hh.symm,by simp [hh.self_of_nhds,h₀],?_⟩
  filter_upwards [hh,hr] with t ht he
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  change (L t).1 = t.1 at hf
  change φ ((L t).1 + δ (L t).2) - φ (L t).1 = t.2 at hs
  rw [ht,← hf]
  exact sub_eq_iff_eq_add'.mp hs

end
end ZilberPink.ComplexGerms.LocalBranch
