import ZilberPink.BKUAnchorNorm

/-!
# Varying the common point in the closure

Separate neighborhoods are chosen at the limit point x and the
mark y. A nearby limit point is allowed when integral vectors of
type p at x retain that type in the marking at x.
-/

namespace ZilberPink.Coordinates.Variation

open Set Matrix Filter Tensor
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (x : B.X) {y : B.X} {u : Vec r} {p : ℤ}

private theorem near_equal_anchorNorm (hy : u ∈ piece V.label (V.H y y) p) :
    ∃ H : B.X → Prop, B.M.Near x H ∧ B.M.Near y (fun t => ∀ x', H x' →
      x' ∈ V.patch x ∧ ∀ w, IntegralVec w → V.anchorNorm x x' p w = V.anchorNorm y t p u →
        w ∈ piece V.label (V.H x x) p) := by
  classical
  let K := (V.anchorNorm y y p u).1 + 1
  have hC := V.continuousAt_anchorForm x
  obtain ⟨F,_,hF⟩ := MetricCompact.finite_integral_near (S:=univ)
    (fun i j => (continuousAt_pi.mp (continuousAt_pi.mp hC i) j).continuousWithinAt)
    (weil_posDef (V.polarized x x (V.covers x))) K
  rw [nhdsWithin_univ] at hF
  have hc := V.continuousAt_anchorNorm y p u
  have hb : ∀ᶠ t in 𝓝 (B.M.point y), (V.anchorNorm y (B.M.value t) p u).1 ≤ K :=
    (hc.fst.eventually_lt continuousAt_const (lt_add_one _)).mono fun _ h => h.le
  have he : ∀ᶠ t in 𝓝 (B.M.point x,B.M.point y), ∀ w ∈ F,
      V.anchorNorm x (B.M.value t.1) p w = V.anchorNorm y (B.M.value t.2) p u →
        V.anchorNorm x x p w = V.anchorNorm y y p u := by
    refine (eventually_all_finset F).mpr fun w _ => ?_
    by_cases h : V.anchorNorm x x p w = V.anchorNorm y y p u
    · exact Eventually.of_forall fun _ _ => h
    have hsub : ContinuousAt (fun t : B.M.Points × B.M.Points =>
        V.anchorNorm x (B.M.value t.1) p w - V.anchorNorm y (B.M.value t.2) p u)
        (B.M.point x,B.M.point y) :=
      ((V.continuousAt_anchorNorm x p w).comp_of_eq
        (continuousAt_fst : ContinuousAt Prod.fst (B.M.point x,B.M.point y)) rfl).sub
        (hc.comp_of_eq (continuousAt_snd : ContinuousAt Prod.snd (B.M.point x,B.M.point y)) rfl)
    exact (hsub.eventually_ne (sub_ne_zero.mpr h)).mono fun _ ht hh => (ht (sub_eq_zero.mpr hh)).elim
  obtain ⟨U,hU,W,hW,he'⟩ := mem_nhds_prod_iff.mp he
  let H := fun z => B.M.point z ∈ U ∧ z ∈ V.patch x ∧
      ∀ w, IntegralVec w → (V.anchorNorm x z p w).1 ≤ K → w ∈ F
  have hH : B.M.Near x H := by
    apply (B.M.eventually_point_iff x (fun t => H (B.M.value t))).mp
    have hm : ∀ᶠ t in 𝓝 (B.M.point x), B.M.value t ∈ V.patch x :=
      (B.M.eventually_point_iff _ _).mpr (V.openPatch _ _ (V.covers x))
    exact inter_mem hU (hm.and hF)
  refine ⟨H,hH,?_⟩
  have ht : B.M.Near y (fun t => B.M.point t ∈ W ∧ (V.anchorNorm y t p u).1 ≤ K) :=
    (B.M.eventually_point_iff y (fun t => t ∈ W ∧ (V.anchorNorm y (B.M.value t) p u).1 ≤ K)).mp (inter_mem hW hb)
  refine ht.mono fun t ht z hz => ⟨hz.2.1,fun w hw hw' => ?_⟩
  have hm := hz.2.2 w hw (by rw [hw'];exact ht.2)
  have h₀ := he' (show (B.M.point z,B.M.point t) ∈ U ×ˢ W from ⟨hz.1,ht.1⟩) w hm hw'
  apply (AnchorNorm.zero_iff (V.polarized x x (V.covers x)) p w).mp
  change (V.anchorNorm x x p w).2 = 0
  rw [h₀]
  exact (AnchorNorm.zero_iff (V.polarized y y (V.covers y)) p u).mpr hy

theorem near_piece_of_moving_anchor (hu : IntegralVec u) (hy : u ∈ piece V.label (V.H y y) p) :
    ∃ H : B.X → Prop, B.M.Near x H ∧ B.M.Near y (fun t => ∀ (ht : t ∈ V.patch y) (A : ModelObj)
      (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f) (a : A.X), f a = t → ∀ x' : B.X, H x' →
      (∀ w, IntegralVec w → w ∈ piece V.label (V.H x x) p → w ∈ piece V.label (V.H x x') p) →
      B.M.point x' ∈ closure (range (B.M.point ∘ f)) →
      (V.pullback hf).FiniteMonodromyOrbit a ((V.transition (V.covers t) ht).l.mulVec u) →
      u ∈ piece V.label (V.H y t) p) := by
  obtain ⟨H,hH,h⟩ := V.near_equal_anchorNorm x hy
  refine ⟨H,hH,h.mono ?_⟩
  intro t he ht A f hf a ha z hz hp hc hv
  subst t
  obtain ⟨hx,hm⟩ := he z hz
  let v := (V.transition (V.covers (f a)) ht).l.mulVec u
  have hi : IntegralVec v := hu.mulVec (V.transition_integral (V.covers (f a)) ht).1
  obtain ⟨F,hF,hF'⟩ := V.finite_anchorNorm z (V.anchorNorm (f a) (f a) p v).1
  obtain ⟨b,hb,heq⟩ := hF' A f hf a p v hc hi hv le_rfl
  let w := (V.transition hx (V.covers z)).l.mulVec b
  have hw : IntegralVec w := (hF b hb).mulVec (V.transition_integral hx (V.covers z)).1
  have hw' : V.anchorNorm x z p w = V.anchorNorm y (f a) p u :=
    (V.anchorNorm_transition hx (V.covers z) p b).trans
      (heq.trans (V.anchorNorm_transition (V.covers (f a)) ht p u))
  apply (AnchorNorm.zero_iff (V.polarized y (f a) ht) p u).mp
  change (V.anchorNorm y (f a) p u).2 = 0
  rw [←hw']
  exact (AnchorNorm.zero_iff (V.polarized x z hx) p w).mpr (hp w hw (hm w hw hw'))

theorem near_piece_of_moving_anchor_rational (hu : ∀ j, ∃ q : ℚ, (q:ℂ) = u j)
    (hy : u ∈ piece V.label (V.H y y) p) :
    ∃ H : B.X → Prop, B.M.Near x H ∧ B.M.Near y (fun t => ∀ (ht : t ∈ V.patch y) (A : ModelObj)
      (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f) (a : A.X), f a = t → ∀ x' : B.X, H x' →
      (∀ w, IntegralVec w → w ∈ piece V.label (V.H x x) p → w ∈ piece V.label (V.H x x') p) →
      B.M.point x' ∈ closure (range (B.M.point ∘ f)) →
      (V.pullback hf).FiniteMonodromyOrbit a ((V.transition (V.covers t) ht).l.mulVec u) →
      u ∈ piece V.label (V.H y t) p) := by
  choose q hq using hu
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  let c : ℂ := (d:ℤ)
  have hn : c ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.property)
  have hi : IntegralVec (c • u) := by
    intro j
    obtain ⟨a,ha⟩ := hd j
    have he : (a:ℚ) = (d:ℤ) * q j := by simpa [zsmul_eq_mul] using ha
    refine ⟨a,?_⟩
    change (a:ℂ) = ((d:ℤ):ℂ) * u j
    rw [←hq j]
    exact_mod_cast he
  obtain ⟨H,hH,h⟩ := V.near_piece_of_moving_anchor x hi (FiniteMonodromy.columns_smul hy c)
  refine ⟨H,hH,h.mono fun t he ht A f hf a ha z hz hp hx hv => ?_⟩
  have hv' : (V.pullback hf).FiniteMonodromyOrbit a ((V.transition (V.covers t) ht).l.mulVec (c • u)) := by
    rw [mulVec_smul]
    exact (V.pullback hf).finiteOrbit_of_equivariant hv (fun v => c • v) (fun _ _ => mulVec_smul ..)
  have hh := FiniteMonodromy.columns_smul (he ht A f hf a ha z hz hp hx hv') c⁻¹
  rwa [smul_smul,inv_mul_cancel₀ hn,one_smul] at hh

end
end ZilberPink.Coordinates.Variation
