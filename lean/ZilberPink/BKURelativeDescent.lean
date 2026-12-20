import ZilberPink.BKURelativePatches
import ZilberPink.PointMotionEscape
import ZilberPink.ABZComponents

/-!
# Finiteness and descent on one arithmetic subvariety

For descent we enlarge a subvariety of smaller defect to an
ordinary optimum of at most the same defect. For finiteness we
sample arithmetic optima of increasing chart cost. Both interior
arguments test only the generic orbit rank of the sampled optimum.
The boundary test still concerns sequences of arithmetic optima.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {Y : Subvariety X}

theorem OptimumJetPatches.mem_arithmetic_limit (hj : V.OptimumJetPatches Y)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics M.chow (Y : Set X))
    {Z : Subvariety X} (hz : Z ≤ Y) {x : X} (hx : x ∈ (Z : Set X)) :
    M.point x ∈ closure {t | ∃ W ∈ M.arithmeticInside (Y : Set X), M.value t ∈ (W : Set X) ∧ V.data.e W ≤ V.data.e Z} := by
  rcases le_or_gt (V.data.e Y) (V.data.e Z) with he | he
  · exact subset_closure ⟨Y,⟨Subset.rfl,hA⟩,hz hx,he⟩
  have inc := sdim_strictMono hs.1
  obtain ⟨T,hT,hzt,hd⟩ := exists_optimal_above sdim V.data.e (inside (Y : Set X)) (sdim Y)
    (fun _ h => inc.monotone h) (fun _ _ _ _ h => inc h) hz
  have hlt : T < Y := lt_of_le_of_ne hT.1 (fun h => (hd.trans_lt he).ne (congrArg V.data.e h))
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu : Tendsto id (I : Filter ℕ) atTop := tendsto_id.mono_left hi
  obtain ⟨g,d,L,D,hg,h⟩ := hj x (hz hx) I id hi hu (5*(2+(n+r*r)))
  obtain ⟨t,W,ht,_,he,_⟩ := D.exists_jet_comparison_rank (b := fun _ => x) (Z := fun _ => T) hs hM hA
    ⟨le_rfl,hu⟩ ((Nat.cast_nonneg _).trans_lt hg) hg.le tendsto_const_nhds
    (.of_forall fun _ => ⟨hzt hx,hT.1⟩) (fun C => hu.eventually (eventually_ge_atTop (C*V.intrinsicHeight T)))
    (fun y hy hm => h (fun _ => T) y hy (hm.mono fun _ hx => ⟨hx,hlt,Or.inl hT⟩))
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨a,ha,hm,hy,hr⟩ := ((ht.eventually hU).and he).exists
  exact ⟨M.point (t a),ha,W a,hy,hm,hr.trans hd⟩

theorem OptimumJetPatches.optima_eq_arithmetic (hj : V.OptimumJetPatches Y)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics M.chow (Y : Set X))
    (hf : (optima V.data.e (M.arithmeticInside (Y : Set X))).Finite) :
    optima V.data.e (inside (Y : Set X)) = optima V.data.e (M.arithmeticInside (Y : Set X)) := by
  apply V.optima_eq_arithmetic_of_dominates
  intro Z hz
  obtain ⟨W,hw,hzw,he⟩ := V.arithmetic_dominates_of_limits hf
    (fun _ hx => hj.mem_arithmetic_limit hs hM hA hz hx)
  exact ⟨W,hw.1,hzw,he⟩

theorem RelativeJetPatches.mem_arithmetic_limit (hj : V.RelativeJetPatches Y)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics M.chow (Y : Set X))
    {Z : Subvariety X} (hz : Z ≤ Y) {x : X} (hx : x ∈ (Z : Set X)) :
    M.point x ∈ closure {t | ∃ W ∈ M.arithmeticInside (Y : Set X), M.value t ∈ (W : Set X) ∧ V.data.e W ≤ V.data.e Z} :=
  (hj.optima hA).mem_arithmetic_limit hs hM hA hz hx

theorem RelativeJetPatches.optima_eq_arithmetic (hj : V.RelativeJetPatches Y)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hA : Chow.DefinedOverAlgebraics M.chow (Y : Set X))
    (hf : (ZilberPink.optima V.data.e (M.arithmeticInside (Y : Set X))).Finite) :
    ZilberPink.optima V.data.e (inside (Y : Set X)) = ZilberPink.optima V.data.e (M.arithmeticInside (Y : Set X)) :=
  (hj.optima hA).optima_eq_arithmetic hs hM hA hf

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.ModelObj

open Filter Set Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r}

private theorem arithmetic_finite_of_optimum (hB : B.M.StableOverAlgebraics) {Y : Subvariety B.X}
    (hA : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) (hj : V.OptimumJetPatches Y)
    (hh : V.HasPointHeightWitnesses (Y : Set B.X)) (he : B.SheetEscapeTest V (Y : Set B.X)) :
    (optima V.data.e (B.M.arithmeticInside (Y : Set B.X))).Finite := by
  let A := (Y : Set B.X)
  classical
  by_contra hn
  have hz' (i : ℕ) : ∃ Z ∈ optima V.data.e (B.M.arithmeticInside A), i+2 ≤ B.M.chartCost Z := by
    by_contra! ht
    apply hn
    exact (B.M.chartBounded_finite (i+2)).subset
      (fun Z hZ => (B.M.chartCost_le_iff hZ.1.2 _).mp (ht Z hZ).le)
  choose Z hz hc using hz'
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let u := B.M.chartCost ∘ Z
  have hu : Tendsto u (I : Filter ℕ) atTop :=
    tendsto_atTop_mono (fun a => (Nat.le_add_right a 2).trans (hc a)) (tendsto_id.mono_left hi)
  let v := V.bandScale ∘ Z
  obtain ⟨c,hs⟩ := hB.exists_separatedSheet_two
  let P := fun a b => B.M.SeparatedSheet (Z a) (u a) (u a ^ c) b ∧
    B.M.SeparatedTests (Z a) (v a) ((v a:ℝ)^c) b
  have hp : ∀ᶠ a in (I : Filter ℕ), ∃ b, P a b := by
    filter_upwards [hu.eventually hs] with a h
    obtain ⟨b,hb,hb'⟩ := h _ ((B.M.chartCost_le_iff (hz a).1.2 _).mp le_rfl) (v a)
      (V.chartCost_le_bandScale _)
    exact ⟨b,hb,by rw [← Nat.cast_pow]; exact hb'⟩
  let b := fun a => if h : ∃ b, P a b then h.choose else Classical.arbitrary B.X
  have hb : ∀ᶠ a in (I : Filter ℕ), P a (b a) := hp.mono fun a h => by
    simpa only [b,dif_pos h] using h.choose_spec
  let f := B.regular_intoAmbient.onPoints
  haveI := B.ambient.M.compactSpace_points_iff.mpr B.ambient_projective.classicallyCompact
  obtain ⟨x,_,ht⟩ := isCompact_univ.ultrafilter_le_nhds (I.map (f ∘ B.M.point ∘ b)) (by simp)
  by_cases hx : x ∈ range f
  · obtain ⟨y,rfl⟩ := hx
    have ht' : Tendsto (B.M.point ∘ b) (I : Filter ℕ) (𝓝 y) :=
      B.intoAmbient_coordinates.isEmbedding_points.isInducing.tendsto_nhds_iff.mpr ht
    have hy : B.M.value y ∈ A := (Y.isClosed.preimage B.M.continuous_value).mem_of_tendsto ht'
      (hb.mono fun a ha => (hz a).1.1 ha.2.1)
    let k := 5*(2+(B.n+r*r))
    obtain ⟨g,d,L,D,hg,hD⟩ := hj _ hy I u hi hu (max k c)
    have hg' : (c : ℝ) < g := (Nat.cast_le.mpr (le_max_right _ _)).trans_lt hg
    have hk' : (k : ℝ) ≤ g := (Nat.cast_le.mpr (le_max_left _ _)).trans hg.le
    apply D.exclude_sheet_samples_rank B.smooth hB hA hh hz hu rfl hg' hk' ht' (hb.mono fun _ h => h.1)
    intro t ht hm
    apply hD Z t ht
    filter_upwards [hm,hu.eventually (eventually_gt_atTop (B.M.chartCost Y))] with a ha hcost
    have hlt : Z a < Y := lt_of_le_of_ne (hz a).1.1 (fun h => hcost.ne' (congrArg B.M.chartCost h))
    exact ⟨ha,hlt,Or.inr (hz a)⟩
  exact (he Z hz hc I hi c b hb x hx ht).elim (Variation.no_sectorJets_of_optimal B.smooth hB hA hi hz hc)
    (Variation.no_chartSectorJets_of_optimal B.smooth hB hA hh hi hz hc)

theorem finite_descent_of_optimum_patches (hB : B.M.StableOverAlgebraics) {Y : Subvariety B.X}
    (ha : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) (hj : V.OptimumJetPatches Y)
    (hh : V.HasPointHeightWitnesses (Y : Set B.X)) (he : B.MotionEscapeTest V (Y : Set B.X)) :
    FiniteWith V.data.e (fun Z => Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)) (Y : Set B.X) := by
  have hf := arithmetic_finite_of_optimum hB ha hj hh (he.sheetEscape hB hh)
  unfold FiniteWith
  rw [hj.optima_eq_arithmetic B.smooth hB ha hf]
  exact ⟨hf,fun _ h => h.1.2⟩

theorem finite_descent_of_relative_patches (hB : B.M.StableOverAlgebraics) {Y : Subvariety B.X}
    (ha : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) (hj : V.RelativeJetPatches Y)
    (hh : V.HasPointHeightWitnesses (Y : Set B.X)) (he : B.MotionEscapeTest V (Y : Set B.X)) :
    FiniteWith V.data.e (fun Z => Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)) (Y : Set B.X) :=
  finite_descent_of_optimum_patches hB ha (hj.optima ha) hh he

theorem finite_descent_of_relative_jets (hB : B.M.StableOverAlgebraics) {Y : Subvariety B.X}
    (ha : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) (hj : V.RelativeJetPatches Y)
    (hh : V.HasPointHeightWitnesses (V.strictDefectLocus Y)) (he : B.MotionEscapeTest V (Y : Set B.X)) :
    FiniteWith V.data.e (fun Z => Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)) (Y : Set B.X) :=
  finite_descent_of_relative_patches hB ha hj (Variation.HasPointHeightWitnesses.of_strictDefect ha hh) he

end
end ZilberPink.Coordinates.ModelObj
