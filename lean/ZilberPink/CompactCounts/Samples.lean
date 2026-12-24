import ZilberPink.PeriodRationalGeneric
import ZilberPink.Isolation.Sections
import ZilberPink.CompactCounts.Counting
import ZilberPink.ABXCuts

/-!
# Generic points and projectors along an ultrafilter

Keep a dense set of generic points of each member while taking a
common limit of the marked Lie spaces.
-/

/-!
## General points in arbitrarily small neighborhoods of a member

Use an ultrafilter containing the residual sets on the member for
the classical topology. Any closed condition holding on the chosen
samples then holds on a relatively open nonempty subset.
-/

namespace ZilberPink.Coordinates.RankSections
open Set Filter Topology
open scoped Topology
noncomputable section

abbrev Points {B : ModelObj} (W : Subvariety B.X) := ↥(B.M.value ⁻¹' (W : Set B.X))
variable {B : ModelObj} {W : Subvariety B.X}

def value (w : Points (B := B) W) := B.M.value w.val

theorem continuous_value : Continuous (value (B := B) (W := W)) :=
  B.M.continuous_value.comp continuous_subtype_val

theorem avoids {D : Set B.X} (hd : IsClosed D) (h : ¬ (W : Set B.X) ⊆ D) :
    ∀ᶠ w : Points W in _root_.residual (Points W), value w ∉ D := by
  let V := value (B := B) (W := W) ⁻¹' Dᶜ
  have ho : IsOpen V := hd.isOpen_compl.preimage continuous_value
  apply residual_of_dense_open ho
  intro t
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have he : Subtype.val '' V = B.M.value ⁻¹' ((W : Set B.X) \ D) := by
    ext w
    exact ⟨fun ⟨s,hs,he⟩ => he ▸ ⟨s.property,hs⟩,fun hw => ⟨⟨w,hw.1⟩,hw.2,rfl⟩⟩
  rw [he,B.M.closure_diff hd h]
  exact t.property

theorem residual_minimal {A : Set (Subvariety B.X)} (h : A.Countable) :
    ∀ᶠ w : Points W in _root_.residual (Points W),
      ∀ Z ∈ A, value w ∈ (Z : Set B.X) → W ≤ Z := by
  have hh (Z : Subvariety B.X) :
      ∀ᶠ w : Points W in _root_.residual (Points W), value w ∈ (Z : Set B.X) → W ≤ Z := by
    by_cases ht : W ≤ Z
    · exact .of_forall fun _ _ => ht
    exact (avoids Z.isClosed ht).mono fun _ hu hv => (hu hv).elim
  letI := h.to_subtype
  have hv := eventually_countable_forall.mpr (fun z : A => hh z)
  exact hv.mono fun _ hz Z hZ => hz ⟨Z,hZ⟩

theorem exists_general_filter (w : Points (B := B) W) :
    ∃ L : Ultrafilter (Points W), (L : Filter _) ≤ 𝓝 w ∧ (L : Filter _) ≤ _root_.residual (Points W) := by
  letI := B.M.locallyCompactSpace_points
  letI : LocallyCompactSpace (Points W) := (W.isClosed.preimage B.M.continuous_value).locallyCompactSpace
  let l := 𝓝 w ⊓ _root_.residual (Points W)
  have : l.NeBot := inf_neBot_iff.mpr fun _ hU _ hV =>
    mem_closure_iff_nhds.mp (dense_of_mem_residual hV w) _ hU
  exact ⟨Ultrafilter.of l,(Ultrafilter.of_le l).trans inf_le_left,(Ultrafilter.of_le l).trans inf_le_right⟩

theorem interior_of_eventual {E : Type*} [TopologicalSpace E] {l : Filter E} [l.NeBot]
    (hl : l ≤ _root_.residual E) {S : Set E} (hS : IsClosed S) (h : S ∈ l) : (interior S).Nonempty := by
  by_contra hn
  have hd : Dense Sᶜ := by
    intro x
    rw [closure_compl,not_nonempty_iff_eq_empty.mp hn,compl_empty]
    exact mem_univ _
  obtain ⟨_,hu,hv⟩ := Filter.nonempty_of_mem (inter_mem h (hl (residual_of_dense_open hS.isOpen_compl hd)))
  exact hv hu

end
end ZilberPink.Coordinates.RankSections

/-!
## A fixed full projector along the samples on one member

A priori the projector in a marking can depend on the point
of the member. At its general points the least denominator is
fixed. The local norm bound therefore leaves a finite choice.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter EndHodge RationalAdvance RankSections
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

theorem boundedRatios_finite (m : ℕ) (H : ℝ) : {v : Vec m | BoundedRatios v H}.Finite := by
  obtain ⟨L,hL⟩ := exists_nat_ge H
  let A := Icc (-(L:ℤ)) (L:ℤ)
  have h (z : ℤ) (hz : ‖(z:ℂ)‖ ≤ H) : z ∈ A := by
    have hc : |(z:ℝ)| ≤ (L:ℝ) := by simpa only [Complex.norm_intCast] using hz.trans hL
    exact abs_le.mp (by exact_mod_cast hc : |z| ≤ (L:ℤ))
  let D := (fun x : ℤ × ℤ => (x.1 : ℂ) / x.2) '' (A ×ˢ A)
  have hD : D.Finite := ((finite_Icc ..).prod (finite_Icc ..)).image _
  apply (Set.Finite.pi' (fun _ : Fin m => hD)).subset
  rintro v ⟨d,hd,hb,hv⟩ j
  obtain ⟨a,ha,ha'⟩ := hv j
  exact ⟨(a,d),⟨h _ ha',h _ hb⟩,(div_eq_iff (Int.cast_ne_zero.mpr hd)).mpr (ha.symm.trans (mul_comm ..))⟩

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {W Y : Subvariety B.X}

theorem point_rank_of_minimal (hW : W ≤ Y) (z : Points W)
    (hz : ∀ Z ∈ relative V Y, value z ∈ (Z : Set B.X) → W ≤ Z) :
    V.data.a (point (value z)) = V.data.a W := by
  have hx : point (value z) ≤ W := singleton_subset_iff.mpr z.property
  obtain ⟨Z,hZ,ht,he⟩ := exists_relative V (hx.trans hW)
  exact (V.domain_mono hx).antisymm ((V.domain_mono (hz Z hZ (ht rfl))).trans_eq he)

theorem constant_projector (hW : W ≤ Y) (L : Ultrafilter (Points W)) (hl : (L : Filter _) ≤ _root_.residual (Points W))
    {i : B.X} {C : ℝ} {M : B.X → Mat (r*r)} (hM : ∀ y, FullAt V i y (M y))
    (hB : ∀ᶠ z in (L : Filter (Points W)), value z ∈ V.patch i ∧ ‖M (value z)‖ ≤ C ∧
        BoundedRatios (pack (M (value z))) (C * lieDenominator V (point (value z)))) :
    ∃ P : Mat (r*r), ‖P‖ ≤ C ∧ ∀ᶠ z in (L : Filter (Points W)),
      value z ∈ V.patch i ∧ FullAt V i (value z) P := by
  have hm := hl (residual_minimal (W := W) (countable_relative V Y))
  let D := {v : Vec ((r*r)*(r*r)) | BoundedRatios v (C * lieDenominator V W)}
  letI : Finite D := (boundedRatios_finite _ _).to_subtype
  have he : ∀ᶠ z in (L : Filter (Points W)), ∃ v : D, v.val = pack (M (value z)) := by
    filter_upwards [hm,hB] with z hz hb
    have hd := denominator_eq_of_same_orbit V (singleton_subset_iff.mpr z.property) (point_rank_of_minimal V hW z hz)
    rw [hd] at hb
    exact ⟨⟨_,hb.2.2⟩,rfl⟩
  obtain ⟨v,hv⟩ := Ultrafilter.eventually_exists_iff.mp he
  have hp : ∀ᶠ z in (L : Filter (Points W)), value z ∈ V.patch i ∧
      ‖unpack v.val‖ ≤ C ∧ FullAt V i (value z) (unpack v.val) := by
    filter_upwards [hv,hB] with z hz hb
    rw [hz,unpack_pack]
    exact ⟨hb.1,hb.2.1,hM _⟩
  obtain ⟨_,_,hh,_⟩ := hp.exists
  exact ⟨_,hh,hp.mono fun _ h => ⟨h.1,h.2.2⟩⟩

end
end ZilberPink.Coordinates.HorizontalDimension

namespace ZilberPink.Coordinates.RankSections
open Set Filter
open scoped Topology
noncomputable section

variable {B : ModelObj} {I : Type}

abbrev Samples (W : I → Subvariety B.X) := Σ i, Points (W i)

variable {W : I → Subvariety B.X} (L : Ultrafilter I)
    (M : ∀ i, Ultrafilter (Points (W i)))

def compound : Ultrafilter (Samples W) :=
  L.bind fun i => (M i).map (Sigma.mk i)

theorem compound_iff {p : Samples W → Prop} :
    (∀ᶠ s in (compound L M : Filter (Samples W)), p s) ↔
    ∀ᶠ i in (L : Filter I), ∀ᶠ w in (M i : Filter (Points (W i))), p ⟨i,w⟩ :=
  eventually_bind

theorem compound_fst : Tendsto (fun s : Samples W => s.1)
    (compound L M) (L : Filter I) :=
  fun _ h => (compound_iff L M).mpr (Eventually.mono h fun _ hi => .of_forall fun _ => hi)

theorem compound_limit {z : ∀ i, Points (W i)} {x : B.M.Points}
    (hm : ∀ i, (M i : Filter _) ≤ 𝓝 (z i))
    (hx : Tendsto (fun i => (z i).val) (L : Filter I) (𝓝 x)) :
    Tendsto (fun s : Samples W => s.2.val) (compound L M : Filter _) (𝓝 x) := by
  intro U hU
  apply (compound_iff L M).mpr
  filter_upwards [hx.eventually (eventually_eventually_nhds.mpr hU)] with i hi
  exact hm i (continuous_subtype_val.continuousAt hi)

end
end ZilberPink.Coordinates.RankSections

/-! ## Recovering dimension from a monic cover of a set of samples -/

namespace ZilberPink.Coordinates.RankSections
open Set Filter Topology
open scoped Topology
noncomputable section
variable {B : ModelObj} {W : Subvariety B.X} {n d : ℕ}

private theorem hit_interior {E : Type*} [TopologicalSpace E] {l : Filter E} [l.NeBot]
    (hl : l ≤ _root_.residual E) {S : Set E} (hs : S ∈ l) : ∃ x ∈ S, closure S ∈ 𝓝 x := by
  obtain ⟨w,hw⟩ := interior_of_eventual hl isClosed_closure (Filter.mem_of_superset hs subset_closure)
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp (interior_subset hw) _ (isOpen_interior.mem_nhds hw)
  exact ⟨v,hv',mem_interior_iff_mem_nhds.mp hv⟩

theorem eventual_to_near (w : Points W) {p : B.X → Prop} (hp : ∀ᶠ v in 𝓝 w, p (value v)) :
    B.M.Near (value w) (fun y => y ∈ (W : Set B.X) → p y) := by
  rw [IsInducing.subtypeVal.nhds_eq_comap] at hp
  obtain ⟨U,hU,hu⟩ := Filter.mem_comap.mp hp
  apply (B.M.eventually_point_iff (value w) (fun z => B.M.value z ∈ (W : Set B.X) → p (B.M.value z))).mp
  exact Filter.mem_of_superset hU fun z hz hw => hu (a := ⟨z,hw⟩) hz

/-- Equations with finite vertical fibers cannot cover a relatively
open subset of a member of dimension greater than the base dimension. -/
theorem dimension_of_samples {l : Filter (Points W)} [l.NeBot] (hl : l ≤ _root_.residual (Points W))
    (j : Fin B.n) (a : Vec B.n) (P : Vec B.n →L[ℂ] Vec d) (f : Vec B.n → Vec n)
    (hf : ∀ u, {z | P z = u ∧ f z = 0}.Finite)
    (h : ∀ᶠ w in l, B.M.rep (value w) j ≠ 0 ∧ AnalyticAt ℂ f (B.M.chart j (value w) - a) ∧
      f (B.M.chart j (value w) - a) = 0) : sdim W ≤ d := by
  let b (x : B.X) := B.M.chart j x - a
  let z (w : Points W) := b (value w)
  let S := {w : Points W | B.M.rep (value w) j ≠ 0 ∧ AnalyticAt ℂ f (z w) ∧ f (z w) = 0}
  obtain ⟨w,hw,hU⟩ := hit_interior hl (show S ∈ l from h)
  have hz (v : Points W) (hj : B.M.rep (value v) j ≠ 0) : ContinuousAt z v := by
    have hh : ContinuousAt (fun t => B.M.chart j (B.M.value t)) v.val := B.M.continuousAt_chart hj
    exact (hh.comp (f := Subtype.val) continuous_subtype_val.continuousAt).sub continuousAt_const
  have hj : ∀ᶠ v in 𝓝 w, B.M.rep (value v) j ≠ 0 :=
    ((B.M.isOpen_chartDomain j).preimage continuous_value).mem_nhds hw.1
  let T := {x | P x = P (z w) ∧ f x = 0} \ {z w}
  have ht : Tᶜ ∈ 𝓝 (z w) := ((show T.Finite from (hf _).subset diff_subset).isClosed.isOpen_compl).mem_nhds (fun h' => h'.2 rfl)
  have hc : ∀ᶠ v in 𝓝 w, P (b (value v)) = P (b (value w)) → value v = value w := by
    filter_upwards [hj,hU,(hz w hw.1).tendsto.eventually hw.2.1.eventually_analyticAt,
      (hz w hw.1).tendsto.eventually ht] with v hv hv' hfa hout he
    have heq : f (z v) = 0 := by
      by_contra hn
      obtain ⟨y,hy,hn'⟩ := ((mem_closure_iff_frequently.mp hv').and_eventually
        ((hfa.continuousAt.comp (hz v hv)).eventually_ne hn)).exists
      exact hn' hy.2.2
    have hh : z v = z w := by
      by_contra hne
      exact hout ⟨⟨he,heq⟩,hne⟩
    exact B.M.eq_of_chart_eq hv hw.1 (sub_left_inj.mp hh)
  have ha : B.M.GermAnalytic (P ∘ b) (value w) :=
    ⟨j,hw.1,fun x => P (x - a),(P.analyticAt _).comp (analyticAt_id.sub analyticAt_const),
      B.M.near_of_forall _ fun _ => rfl⟩
  have h₀ : B.M.GermAnalytic (fun _ => (0 : Vec 0)) (value w) :=
    ⟨j,hw.1,_,analyticAt_const,B.M.near_of_forall _ fun _ => rfl⟩
  have ht' := ProjectiveModel.sdim_le_of_isolated_cut (Y := W) w.property ha h₀
    ((eventual_to_near w (p := fun y => P (b y) = P (b (value w)) → y = value w) hc).mono
      fun _ h' hx hP _ => h' hx hP)
  omega

end
end ZilberPink.Coordinates.RankSections

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter EndHodge RankSections
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {I : Type} {r : ℕ} (V : Variation B.M r)
  {W : I → Subvariety B.X} {Y : Subvariety B.X}
  (L : Ultrafilter I) (N : ∀ i, Ultrafilter (Points (W i)))

/-- In the marking at the limit point, each member supplies a single
projector on its general samples. These projectors have a common norm
bound locally, even when their denominators are unbounded. -/
theorem convergent_projectors {x : B.X} (hw : ∀ i, W i ≤ Y)
    (hn : ∀ i, (N i : Filter _) ≤ _root_.residual (Points (W i)))
    (hx : Tendsto (fun s : Samples W => s.2.val) (compound L N : Filter _) (𝓝 (B.M.point x))) :
    ∃ (P : I → Mat (r*r)) (P₀ : Mat (r*r)), Tendsto P (L : Filter I) (𝓝 P₀) ∧
      ∀ᶠ s in (compound L N : Filter (Samples W)), value s.2 ∈ V.patch x ∧ FullAt V x (value s.2) (P s.1) := by
  classical
  letI := B.M.locallyCompactSpace_points
  have hi : B.M.value ⁻¹' V.patch x ∈ 𝓝 (B.M.point x) :=
    (B.M.eventually_point_iff x _).mpr (V.openPatch _ _ (V.covers x))
  obtain ⟨K,hK,h₀,hsub⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hi)
  have hk : ∀ z ∈ K, B.M.value z ∈ V.patch x := hsub.trans interior_subset
  obtain ⟨C,_,hb⟩ := compact_height V hK hk
  obtain ⟨M,hM⟩ := exists_projectors V x
  let good := fun i => ∀ᶠ z in (N i : Filter (Points (W i))), z.val ∈ K
  have hg : ∀ᶠ i in (L : Filter I), good i :=
    (compound_iff L N).mp (hx.eventually (mem_interior_iff_mem_nhds.mp h₀))
  have he (i) : ∃ P, good i → ‖P‖ ≤ C ∧ ∀ᶠ z in (N i : Filter (Points (W i))),
      value z ∈ V.patch x ∧ FullAt V x (value z) P := by
    by_cases h : good i
    swap
    · exact ⟨0,fun ht => (h ht).elim⟩
    obtain ⟨P,hP,hz⟩ := constant_projector V (hw i) (N i) (hn i) (C:=C) hM (h.mono fun z hz => by
      obtain ⟨T,hT⟩ := hM (value z) (hk _ hz)
      rw [hT]
      exact ⟨hk _ hz,hb (value z) hz _ T⟩)
    exact ⟨P,fun _ => ⟨hP,hz⟩⟩
  choose P hP using he
  have hball : Metric.closedBall 0 C ∈ L.map P := hg.mono fun i hi =>
    mem_closedBall_zero_iff.mpr (hP i hi).1
  obtain ⟨P₀,_,ht⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds (L.map P) (le_principal_iff.mpr hball)
  exact ⟨P,P₀,ht,(compound_iff L N).mpr (hg.mono fun i hi => (hP i hi).2)⟩

end
end ZilberPink.Coordinates.HorizontalDimension
