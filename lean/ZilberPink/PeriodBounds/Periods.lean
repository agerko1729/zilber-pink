import ZilberPink.PeriodBounds.Frame
import ZilberPink.PeriodSlicePieces

/-! # A dimension inequality for the graph of a period map -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter Matrix Topology
open scoped Topology
noncomputable section

variable {B C : ModelObj} {r e : ℕ} {V : Variation B.M r}
  {Y : Subvariety B.X} {Z : Subvariety C.X}

/-- A regular flag along a marked immersed germ forces its algebraic
locus to have dimension at least the number of parameters plus the
dimension of the monodromy orbit on the projected locus. -/
theorem lift_bound {f : C.X → B.X}
    (hf : C.M.RegularInCharts B.M f) {S : C.X → Mat r} (hS : RegularMatrix C S)
    (hu : ∀ y, (S y).det ≠ 0) {k : Vec e → C.X} (hk : C.M.Plot k) (hi : Immersive k)
    (hl : FlagLift (V.pullback hf) S k) {Z : Subvariety C.X}
    (hz : Locus k Z) (hy : Locus (f ∘ k) Y) (P : SmoothPiece B Y) (x : P.B.X) :
    (e : ℤ) + (V.pullback P.regular).monodromyOrbitRank x ≤ sdim Z := by
  obtain ⟨Q, ⟨H⟩⟩ := exists_flagEquation (V.pullback hf) Z
  have he := (hz.image hf).unique hy
  let π := hf.comp Q.piece.regular
  obtain ⟨s, q, ⟨D, hD, hl'⟩, hq, hi', hd, hm⟩ := Q.lift_plot hk hi hz (hl.recenter hk)
  let S' := fun y => D * S (Q.piece.val y)
  have hS' : RegularMatrix Q.piece.B S' := (RegularMatrix.const _ D).mul (hS.comp Q.piece.regular)
  have hu' (y) : (S' y).det ≠ 0 := by unfold S'; rw [det_mul]; exact mul_ne_zero hD (hu _)
  have hg : FlagLift (V.pullback π) S' q := by
    change FlagLift (V.pullback hf) (fun y => D * S y) (Q.piece.val ∘ q)
    unfold FlagLift
    rw [hm.eq_of_nhds]
    exact (hm.and hl').mono fun _ h => h.1.symm ▸ h.2
  have hd' : Locus q (whole Q.piece.B.X) :=
    ⟨Eventually.of_forall fun _ => mem_univ _, fun A hA hm => (hd A hA hm).ge⟩
  let W : SmoothPiece Q.piece.B (whole Q.piece.B.X) :=
    ⟨Q.piece.B, id, Q.piece.B.M.regular_id, IsEmbedding.id, univ, isOpen_univ, by rw [range_id, univ_inter]; rfl⟩
  have hc := (closure_projected_range hf Q.piece).trans (congrArg (fun U : Subvariety B.X => (U : Set B.X)) he)
  rw [← orbitRank_eq_of_piece V π hc P (q 0) x, ← Q.piece.dimension_of_whole]
  exact H.bound hS' hu' hq hi' hd' hg W (q 0)

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## A period-graph dimension inequality

For an immersed germ of dimension e, the algebraic locus of its graph
in a big cell of the flag variety has dimension at least e plus the
dimension of the monodromy orbit on the algebraic locus of its projection.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter SolutionGraph
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {B : ModelObj} {e r : ℕ} {V : Variation B.M r} {Y : Subvariety B.X}

/-- The graph is normalized in the center frame. Its matrix coordinates
are uniquely determined by the flag, with no freely moving basis. -/
theorem period_graph (V : Variation B.M r) {g : Vec e → B.X}
    (hg : B.M.Plot g) (hi : Immersive g) (hy : Locus g Y) :
    ∃ (k : Vec e → (space B r).X) (Z : Subvariety (space B r).X),
      (space B r).M.Plot k ∧ project ∘ k = g ∧
      FlagLift (V.pullback (regular B r)) matrix k ∧
      matrix (k 0) = V.H (g 0) (g 0) ∧
      Locus (B := space B r) k Z ∧ (regular B r).imageClosure Z = Y ∧
      (∀ y ∈ (Z : Set (space B r).X), Normalized V.label (V.H (g 0) (g 0)) (matrix y)) ∧
      ∀ (P : SmoothPiece B Y) (x : P.B.X),
        (e : ℤ) + (V.pullback P.regular).monodromyOrbitRank x ≤ sdim Z := by
  obtain ⟨k, hk, hki, he, hl, h0, hn⟩ := exists_flag_lift V hg hi
  obtain ⟨Z, hz⟩ := exists_locus (B := space B r) hk
  have hy' : Locus (project ∘ k) Y := he.symm ▸ hy
  refine ⟨k, Z, hk, he, hl, h0, hz, (hz.image (regular B r)).unique hy',
    hz.minimal _ (normalized_closed B _ _) hn, ?_⟩
  exact lift_bound (V := V) (regular B r) (regular_matrix B r) unit hk hki hl hz hy'

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Period graphs of nonconstant analytic arcs

The normalization and the algebraic locus refer to the original center.
Only the dimension estimate uses an immersed germ at a nearby point.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter Matrix SolutionGraph
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {Y : Subvariety B.X}

/-- The period-graph dimension bound allows ramification at the center. -/
theorem period_arc (V : Variation B.M r) {g : Vec 1 → B.X}
    (hg : B.M.Plot g) (hn : ¬ ∀ᶠ t in 𝓝 0, g t = g 0) (hy : Locus g Y) :
    ∃ (k : Vec 1 → (space B r).X) (Z : Subvariety (space B r).X),
      (space B r).M.Plot k ∧ project ∘ k = g ∧
      FlagLift (V.pullback (regular B r)) matrix k ∧
      matrix (k 0) = V.H (g 0) (g 0) ∧
      Locus (B := space B r) k Z ∧ (regular B r).imageClosure Z = Y ∧
      (∀ y ∈ (Z : Set (space B r).X), Normalized V.label (V.H (g 0) (g 0)) (matrix y)) ∧
      ∀ (P : SmoothPiece B Y) (x : P.B.X),
        1 + (V.pullback P.regular).monodromyOrbitRank x ≤ sdim Z := by
  obtain ⟨k, hk, he, hl, h0, hN⟩ := flag_of_plot V hg
  obtain ⟨Z, hz⟩ := exists_locus (B := space B r) hk
  have hy' : Locus (project ∘ k) Y := he.symm ▸ hy
  refine ⟨k, Z, hk, he, hl, h0, hz, (hz.image (regular B r)).unique hy',
    hz.minimal _ (normalized_closed B _ _) hN, ?_⟩
  have hn' : ¬ ∀ᶠ t in 𝓝 0, k t = k 0 := by
    intro hc
    apply hn
    rw [← he]
    exact hc.mono fun _ ht => congrArg project ht
  have hc := (hk.eventually_plot.and (hz.recenter hk)).and
    ((hy'.recenter (he.symm ▸ hg)).and (hl.recenter hk))
  obtain ⟨s, hi, ⟨hk', hz'⟩, hy'', D, hD, hl'⟩ :=
    ((immersive_punctured (B := space B r) hk hn').and (hc.filter_mono nhdsWithin_le_nhds)).exists
  have hu (y : (space B r).X) : (D * matrix y).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero hD (unit y)
  exact lift_bound (V := V) (regular B r) ((RegularMatrix.const _ D).mul (regular_matrix B r)) hu hk' hi hl' hz' hy''

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## A maximal rank slice of a period germ

Recenter where the chart differential has locally maximal rank.
The constant rank theorem gives a section with the same image germ,
so its algebraic locus and the lifted flag relation are preserved.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter Module Function
open scoped Topology
noncomputable section

variable {C : ModelObj} {d r : ℕ} {k : Vec d → C.X} {j : Fin C.n}

private theorem slice_image (hk : C.M.Plot k) (hj : C.M.rep (k 0) j ≠ 0)
    (hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ (C.M.chart j ∘ k) t).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ (C.M.chart j ∘ k) 0).toLinearMap.range) :
    ∃ (e : ℕ) (g : Vec e → C.X), e = finrank ℂ (fderiv ℂ (C.M.chart j ∘ k) 0).toLinearMap.range ∧
      C.M.Plot g ∧ Immersive g ∧ g 0 = k 0 ∧
      ∀ p : C.X → Prop, (∀ᶠ t in 𝓝 0, p (g t)) ↔ (∀ᶠ t in 𝓝 0, p (k t)) := by
  let F := C.M.chart j ∘ k
  have hf := hk.analytic_chart hj
  have hU := hk.eventually_of_near (C.M.near_of_isOpen (C.M.isOpen_chartDomain j) hj)
  let U := (fderiv ℂ F 0).toLinearMap.range
  obtain ⟨P, h, hh, h₀, hproj, hrec⟩ := ConstantRank.exists_slice hf hr
  let L := (finBasis ℂ U).equivFun.toContinuousLinearEquiv
  let x := P (F 0)
  let A := fun t => x + L.symm t
  let B := fun s => L (P (F s) - x)
  let u := h ∘ A
  have ha : AnalyticAt ℂ A 0 := analyticAt_const.add (L.symm.analyticAt _)
  have ha₀ : A 0 = x := by simp [A]
  have hu : AnalyticAt ℂ u 0 := hh.comp_of_eq ha ha₀
  have hu₀ : u 0 = 0 := (congrArg h ha₀).trans h₀
  have ht : Tendsto u (𝓝 0) (𝓝 0) := hu₀ ▸ hu.continuousAt.tendsto
  have hb : Tendsto B (𝓝 0) (𝓝 0) := by
    have hB : AnalyticAt ℂ B 0 := (L.analyticAt _).comp (((P.analyticAt _).comp hf).sub analyticAt_const)
    simpa [B,x] using hB.continuousAt.tendsto
  have hG : AnalyticAt ℂ (F ∘ u) 0 := hf.comp_of_eq hu hu₀
  have hleft : P ∘ (F ∘ u) =ᶠ[𝓝 0] A := (ha₀ ▸ ha.continuousAt.tendsto).eventually hproj
  have hi := ((P.hasFDerivAt.comp 0 hG.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hleft.symm).unique
    (L.symm.hasFDerivAt.const_add x)
  have hright : k =ᶠ[𝓝 0] (k ∘ u) ∘ B := by
    filter_upwards [hU, (ht.comp hb).eventually hU, hrec] with s hs hs' he
    refine C.M.eq_of_chart_eq hs hs' ?_
    change F s = F (h (A (B s)))
    rw [show A (B s) = P (F s) by simp [A,B]]
    exact he
  refine ⟨finrank ℂ U, k ∘ u, rfl, ⟨j, ht.eventually hU, hG⟩, ⟨j, (ht.eventually hU).self_of_nhds, ?_⟩,
    congrArg k hu₀, fun p => ⟨?_, ht.eventually⟩⟩
  · intro a b hab
    apply L.symm.injective
    exact (DFunLike.congr_fun hi a).symm.trans ((congrArg P hab).trans (DFunLike.congr_fun hi b))
  intro h
  filter_upwards [hright, hb.eventually h] with s he hs
  rwa [he]

/-- Choose the slice dimension to bound the differential rank throughout a neighborhood. -/
theorem FlagLift.rank_slice {W : Variation C.M r} {S : C.X → Mat r} {Z : Subvariety C.X}
    (hl : FlagLift W S k) (hk : C.M.Plot k) (hz : Locus k Z) (hj : C.M.rep (k 0) j ≠ 0)
    (hS : RegularMatrix C S) (hu : ∀ y, (S y).det ≠ 0) :
    ∃ (e : ℕ) (g : Vec e → C.X) (S' : C.X → Mat r),
      (∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ (C.M.chart j ∘ k) t).toLinearMap.range ≤ e) ∧
      C.M.Plot g ∧ Immersive g ∧
      Locus g Z ∧ RegularMatrix C S' ∧ (∀ y, (S' y).det ≠ 0) ∧ FlagLift W S' g := by
  classical
  have hj := hk.eventually_of_near (C.M.near_of_isOpen (C.M.isOpen_chartDomain j) hj)
  let F := C.M.chart j ∘ k
  let R := fun t => finrank ℂ (fderiv ℂ F t).toLinearMap.range
  have hb : ∃ n, ∀ᶠ t in 𝓝 0, R t ≤ n :=
    ⟨finrank ℂ (Vec C.n), .of_forall fun _ => Submodule.finrank_le _⟩
  have hm : ∃ᶠ t in 𝓝 0, Nat.find hb ≤ R t := by
    intro h
    have h₀ := h.self_of_nhds
    have he := Nat.find_min' hb (h.mono fun t ht => show R t ≤ Nat.find hb - 1 by omega)
    omega
  obtain ⟨s, hs, hmax, hj', hk', hz', D, hD, hl'⟩ :=
    (hm.and_eventually ((Nat.find_spec hb).eventually_nhds.and
      (hj.and (hk.eventually_plot.and ((hz.recenter hk).and (hl.recenter hk)))))).exists
  have ht : Tendsto (fun t : Vec d => s + t) (𝓝 0) (𝓝 s) := by
    simpa using (continuous_const_add s).tendsto (0 : Vec d)
  have hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ (fun u => F (s + u)) t).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ (fun u => F (s + u)) 0).toLinearMap.range := by
    filter_upwards [ht.eventually hmax] with t h
    rw [fderiv_comp_add_left, fderiv_comp_add_left, add_zero]
    exact h.trans hs
  obtain ⟨e, g, heq, hg, hi, h₀, he⟩ := slice_image hk' (j := j) (by simpa using hj') hr
  have hZ : Locus g Z := ⟨(he _).mpr hz'.lands, fun A hA h => hz'.minimal A hA ((he _).mp h)⟩
  refine ⟨e, g, fun y => D * S y, ?_, hg, hi, hZ, (RegularMatrix.const _ D).mul hS,
    fun y => by rw [Matrix.det_mul]; exact mul_ne_zero hD (hu y), ?_⟩
  · change e = finrank ℂ (fderiv ℂ (fun u => F (s + u)) 0).toLinearMap.range at heq
    rw [fderiv_comp_add_left, add_zero] at heq
    exact (Nat.find_spec hb).mono fun _ h => h.trans (hs.trans_eq heq.symm)
  unfold FlagLift
  rw [h₀]
  exact (he (fun y => ∀ p, step W.label (D * S y) p = step W.label (W.H (k (s + 0)) y) p)).mpr hl'

/-- A nonconstant flag germ has an immersed representative of positive
dimension with the same Zariski closure. The regular frame changes only
by a constant matrix on the left. -/
theorem FlagLift.exists_immersive {W : Variation C.M r} {S : C.X → Mat r} {Z : Subvariety C.X}
    (hl : FlagLift W S k) (hk : C.M.Plot k) (hz : Locus k Z) (hn : ¬ ∀ᶠ t in 𝓝 0, k t = k 0)
    (hS : RegularMatrix C S) (hu : ∀ y, (S y).det ≠ 0) :
    ∃ (e : ℕ) (g : Vec e → C.X) (S' : C.X → Mat r), 0 < e ∧ C.M.Plot g ∧ Immersive g ∧
      Locus g Z ∧ RegularMatrix C S' ∧ (∀ y, (S' y).det ≠ 0) ∧ FlagLift W S' g := by
  obtain ⟨j, hj, _⟩ := show C.M.Plot k from hk
  obtain ⟨e, g, S', _, hg, hi, hZ, hS', hu', hl'⟩ := hl.rank_slice hk hz hj.self_of_nhds hS hu
  refine ⟨e, g, S', ?_, hg, hi, hZ, hS', hu', hl'⟩
  by_contra! h
  obtain rfl : e = 0 := Nat.eq_zero_of_not_pos (not_lt.mpr h)
  letI := C.M.t1
  have hc := hZ.minimal {g 0} isClosed_singleton (.of_forall fun t => congrArg g (Subsingleton.elim t 0))
  exact hn (hz.lands.mono fun _ h => (hc h).trans (hc hz.lands.self_of_nhds).symm)

/-- The rank formulation works even at a critical point. The solution
need only represent the marked flag on the germ. -/
theorem lift_rank {B : ModelObj} {V : Variation B.M r}
    {f : C.X → B.X} (hf : C.M.RegularInCharts B.M f) {S : C.X → Mat r}
    (hS : RegularMatrix C S) (hu : ∀ y, (S y).det ≠ 0)
    (hl : FlagLift (V.pullback hf) S k) (hk : C.M.Plot k) (hj : C.M.rep (k 0) j ≠ 0)
    {Z : Subvariety C.X} (hz : Locus k Z) (Q : SmoothPiece B (hf.imageClosure Z)) (x : Q.B.X) :
    ∀ᶠ t in 𝓝 0, (finrank ℂ (fderiv ℂ (C.M.chart j ∘ k) t).toLinearMap.range : ℤ) +
      (V.pullback Q.regular).monodromyOrbitRank x ≤ sdim Z := by
  obtain ⟨e, g, S', hr, hg, hi, hZ, hS', hu', hl'⟩ := hl.rank_slice hk hz hj hS hu
  have h := lift_bound (V := V) hf hS' hu' hg hi hl' hZ (hZ.image hf) Q x
  filter_upwards [hr] with t ht
  omega

end
end ZilberPink.Coordinates.HorizontalDimension
