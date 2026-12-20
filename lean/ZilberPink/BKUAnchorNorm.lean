import ZilberPink.BKUAnchorNormFinite

/-!
# Nearby Hodge components on images with a common point in their closure

The neighborhood depends only on the two ambient points, the vector
and its index. Neither point has to lie in the image. The point
in the classical closure can be singular on the image closure.
-/

namespace ZilberPink.Coordinates.Variation

open Set Matrix Filter Tensor
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (x : B.X) {y : B.X} {u : Vec r}

theorem near_anchorNorm (p : ℤ) (hu : IntegralVec u) :
    B.M.Near y (fun t => ∀ (ht : t ∈ V.patch y) (A : ModelObj) (f : A.X → B.X)
      (hf : A.M.RegularInCharts B.M f) (a : A.X), f a = t → B.M.point x ∈ closure (range (B.M.point ∘ f)) →
      (V.pullback hf).FiniteMonodromyOrbit a ((V.transition (V.covers t) ht).l.mulVec u) →
      V.anchorNorm y t p u = V.anchorNorm y y p u) := by
  classical
  let K := (V.anchorNorm y y p u).1 + 1
  obtain ⟨F,_,hF⟩ := V.finite_anchorNorm x K
  have hc := V.continuousAt_anchorNorm y p u
  have hb : B.M.Near y (fun t => (V.anchorNorm y t p u).1 ≤ K) := by
    apply (B.M.eventually_point_iff y (fun t => (V.anchorNorm y (B.M.value t) p u).1 ≤ K)).mp
    exact (hc.fst.eventually_lt continuousAt_const (lt_add_one _)).mono fun _ h => h.le
  have he : B.M.Near y (fun t => ∀ v ∈ F, V.anchorNorm y t p u = V.anchorNorm x x p v →
      V.anchorNorm y y p u = V.anchorNorm x x p v) := by
    apply (B.M.eventually_point_iff y (fun t => ∀ v ∈ F, V.anchorNorm y (B.M.value t) p u = V.anchorNorm x x p v →
      V.anchorNorm y y p u = V.anchorNorm x x p v)).mp
    refine (eventually_all_finset F).mpr fun v _ => ?_
    by_cases h : V.anchorNorm y y p u = V.anchorNorm x x p v
    · exact Eventually.of_forall fun _ _ => h
    exact (hc.eventually_ne h).mono fun _ ht hh => (ht hh).elim
  refine (hb.and he).mono ?_
  rintro t ⟨hK,hd⟩ ht A f hf a ha hx hv
  subst t
  let v := (V.transition (V.covers (f a)) ht).l.mulVec u
  have hi : IntegralVec v := hu.mulVec (V.transition_integral (V.covers (f a)) ht).1
  have hm : V.anchorNorm (f a) (f a) p v = V.anchorNorm y (f a) p u :=
    V.anchorNorm_transition (V.covers (f a)) ht p u
  obtain ⟨b,hb',he'⟩ := hF A f hf a p v hx hi hv (by rw [hm];exact hK)
  have hh := (he'.trans hm).symm
  exact hh.trans (hd b hb' hh).symm

variable {p : ℤ}

/-- Finite monodromy orbit on any such smooth source suffices. -/
theorem near_piece_of_anchor (hu : IntegralVec u) (hy : u ∈ piece V.label (V.H y y) p) :
    B.M.Near y (fun t => ∀ (ht : t ∈ V.patch y) (A : ModelObj) (f : A.X → B.X)
      (hf : A.M.RegularInCharts B.M f) (a : A.X), f a = t → B.M.point x ∈ closure (range (B.M.point ∘ f)) →
      (V.pullback hf).FiniteMonodromyOrbit a ((V.transition (V.covers t) ht).l.mulVec u) →
      u ∈ piece V.label (V.H y t) p) := by
  refine (V.near_anchorNorm x p hu).mono fun t he ht A f hf a ha hx hv => ?_
  apply (AnchorNorm.zero_iff (V.polarized y t ht) p u).mp
  change (V.anchorNorm y t p u).2 = 0
  rw [he ht A f hf a ha hx hv]
  exact (AnchorNorm.zero_iff (V.polarized y y (V.covers y)) p u).mpr hy

/-- It is enough to have rational coordinates in the central marking. -/
theorem near_piece_of_anchor_rational (hu : ∀ j, ∃ q : ℚ, (q:ℂ) = u j) (hy : u ∈ piece V.label (V.H y y) p) :
    B.M.Near y (fun t => ∀ (ht : t ∈ V.patch y) (A : ModelObj) (f : A.X → B.X)
      (hf : A.M.RegularInCharts B.M f) (a : A.X), f a = t → B.M.point x ∈ closure (range (B.M.point ∘ f)) →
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
  refine (V.near_piece_of_anchor x hi (FiniteMonodromy.columns_smul hy c)).mono fun t he ht A f hf a ha hx hv => ?_
  have hv' : (V.pullback hf).FiniteMonodromyOrbit a ((V.transition (V.covers t) ht).l.mulVec (c • u)) := by
    rw [mulVec_smul]
    exact (V.pullback hf).finiteOrbit_of_equivariant hv (fun v => c • v) (fun _ _ => mulVec_smul ..)
  have hh := FiniteMonodromy.columns_smul (he ht A f hf a ha hx hv') c⁻¹
  rwa [smul_smul,inv_mul_cancel₀ hn,one_smul] at hh

end
end ZilberPink.Coordinates.Variation
