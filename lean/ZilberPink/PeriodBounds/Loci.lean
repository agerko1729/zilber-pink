import ZilberPink.ArcResolutionDone
import ZilberPink.ChosenModel
import ZilberPink.PeriodBounds.Coordinates
import ZilberPink.PlotLift

/-! # Loci of holomorphic germs -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Matrix Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B C : ModelObj} {e : ℕ}

/-- The smallest Zariski-closed set containing the germ. -/
structure Locus (g : Vec e → B.X) (Y : Subvariety B.X) : Prop where
  lands : ∀ᶠ t in 𝓝 0, g t ∈ (Y : Set B.X)
  minimal : ∀ S : Set B.X, IsClosed S → (∀ᶠ t in 𝓝 0, g t ∈ S) → (Y : Set B.X) ⊆ S

/-- Immersion in an affine chart through the center. -/
def Immersive (g : Vec e → B.X) : Prop :=
  ∃ j, B.M.rep (g 0) j ≠ 0 ∧ Function.Injective (fderiv ℂ (B.M.chart j ∘ g) 0)

variable {g : Vec e → B.X} {Y : Subvariety B.X}

theorem exists_locus (hg : B.M.Plot g) : ∃ Y : Subvariety B.X, Locus g Y := by
  obtain ⟨δ, hδ, hp⟩ := Metric.mem_nhds_iff.mp hg.eventually_plot
  let U := Metric.ball (0 : Vec e) δ
  have h0 : (0 : Vec e) ∈ U := Metric.mem_ball_self hδ
  have ha : ∀ s ∈ U, B.M.Plot (fun t => g (s + t)) := fun _ h => hp h
  have hc : IsPreconnected U := (convex_ball _ _).isPreconnected
  have hi : IsIrreducible (g '' U) := by
    refine ⟨⟨g 0, mem_image_of_mem _ h0⟩, ?_⟩
    rintro S W hS hW ⟨_,⟨s, hs, rfl⟩, h₁⟩ ⟨_,⟨w, hw, rfl⟩, h₂⟩
    by_contra hn
    have hh : ∀ᶠ t in 𝓝 s, g t ∈ Wᶜ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hs,
        B.M.avoid_near (ha s hs) hS.isClosed_compl (not_not.mpr h₁)] with t ht ht' ht''
      exact hn ⟨_, mem_image_of_mem _ ht, not_not.mp ht', ht''⟩
    exact B.M.continue_closed hc ha hW.isClosed_compl hs hh hw h₂
  refine ⟨⟨_,hi.closure,isClosed_closure⟩,
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ) (fun t ht => subset_closure (mem_image_of_mem _ ht)),
    fun S hS hs => closure_minimal ?_ hS⟩
  exact image_subset_iff.mpr (B.M.continue_closed hc ha hS h0 hs)

theorem Locus.image (h : Locus g Y) {f : B.X → C.X} (hf : B.M.RegularInCharts C.M f) :
    Locus (f ∘ g) (hf.imageClosure Y) :=
  ⟨h.lands.mono fun _ ht => subset_closure (mem_image_of_mem _ ht),
    fun _ hc he => closure_minimal (image_subset_iff.mpr
      (h.minimal _ (hc.preimage hf.continuous) he)) hc⟩

theorem Locus.unique (h : Locus g Y) {Z : Subvariety B.X} (h' : Locus g Z) : Y = Z :=
  le_antisymm (h.minimal _ Z.isClosed h'.lands) (h'.minimal _ Y.isClosed h.lands)

theorem Immersive.recenter (hi : Immersive g) (hg : B.M.Plot g) :
    ∀ᶠ s in 𝓝 0, Immersive (fun t => g (s + t)) := by
  obtain ⟨j, hj, hinj⟩ := hi
  have hp := hg.eventually_of_near (B.M.near_of_isOpen (B.M.isOpen_chartDomain j) hj)
  have ha := hg.analytic_chart hj
  have h : ∀ᶠ t in 𝓝 0, Function.Injective (fderiv ℂ (B.M.chart j ∘ g) t) :=
    ha.fderiv.continuousAt (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
  filter_upwards [hp, h] with s hs hs'
  refine ⟨j, by simpa using hs, ?_⟩
  change Function.Injective (fderiv ℂ (fun t => (B.M.chart j ∘ g) (s + t)) 0)
  rwa [fderiv_comp_add_left, add_zero]

theorem Locus.recenter (h : Locus g Y) (hg : B.M.Plot g) :
    ∀ᶠ s in 𝓝 0, Locus (fun t => g (s + t)) Y := by
  obtain ⟨δ, hδ, hp⟩ := Metric.mem_nhds_iff.mp hg.eventually_plot
  filter_upwards [Metric.ball_mem_nhds 0 hδ, h.lands.eventually_nhds] with s hs hy
  have ht : Tendsto (fun t : Vec e => s + t) (𝓝 0) (𝓝 s) := by
    simpa using (continuous_const_add s).tendsto (0 : Vec e)
  refine ⟨ht.eventually hy, fun S hS he => h.minimal S hS ?_⟩
  have hts : Tendsto (fun t : Vec e => t - s) (𝓝 s) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun t : Vec e => t - s)).tendsto s
  have he' : ∀ᶠ t in 𝓝 s, g t ∈ S := by
    simpa using hts.eventually he
  exact Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ)
    (B.M.continue_closed (convex_ball _ _).isPreconnected (fun _ hu => hp hu) hS hs he')

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## A horizontal germ on an open patch of its algebraic locus
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {e r : ℕ} {g g' : Vec e → B.X} {Y : Subvariety B.X}

theorem Immersive.congr (hi : Immersive g) (h : g =ᶠ[𝓝 0] g') : Immersive g' := by
  obtain ⟨j, hj, hh⟩ := hi
  exact ⟨j, h.eq_of_nhds ▸ hj, ((h.fun_comp (B.M.chart j)).fderiv_eq (𝕜 := ℂ)) ▸ hh⟩

/-- Choose a nearby center on the patch, retaining any specified germ condition. -/
theorem Patch.lift_plot (P : Patch B Y) (hg : B.M.Plot g)
    (hi : Immersive g) (hd : Locus g Y) {p : Vec e → Prop} (hp : ∀ᶠ s in 𝓝 0, p s) :
    ∃ (s : Vec e) (q : Vec e → P.piece.B.X), p s ∧ P.piece.B.M.Plot q ∧
      Immersive (B := P.piece.B) q ∧ DenseGerm (B := P.piece.B) q ∧
      P.piece.val ∘ q =ᶠ[𝓝 0] fun t => g (s + t) := by
  classical
  have hU : ∃ᶠ s in 𝓝 0, g s ∈ P.U := by
    intro h
    obtain ⟨x, hx, hy⟩ := P.nonempty
    exact hd.minimal _ P.isOpen.isClosed_compl h hy hx
  obtain ⟨s, hs, hps, hgs, his, hds⟩ := (hU.and_eventually
    (hp.and (hg.eventually_plot.and ((hi.recenter hg).and (hd.recenter hg))))).exists
  let a := fun t => g (s + t)
  have hx : a 0 ∈ P.U := by simpa [a] using hs
  have hm : ∀ᶠ t in 𝓝 0, a t ∈ P.U ∩ (Y : Set B.X) :=
    (hgs.eventually_of_near (B.M.near_of_isOpen P.isOpen hx)).and hds.lands
  let q : Vec e → P.piece.B.X := fun t =>
    if h : a t ∈ P.U ∩ (Y : Set B.X) then ⟨a t, h⟩ else ⟨a 0, hm.self_of_nhds⟩
  have hq : P.piece.val ∘ q =ᶠ[𝓝 0] a := hm.mono fun t ht => by
    change P.piece.val (q t) = _
    simp only [q, dif_pos ht]
    rfl
  have hg' : B.M.Plot (P.piece.val ∘ q) := by
    obtain ⟨j, hj, ha⟩ := hgs
    exact ⟨j, (hq.and hj).mono (fun _ h => h.1.symm ▸ h.2),
      ha.congr (hq.symm.fun_comp (B.M.chart j))⟩
  refine ⟨s, q, hps, hg', his.congr hq.symm, ?_, hq⟩
  intro S hc he
  obtain ⟨Z, hZ, hh⟩ := P.piece.embedding.isInducing.isClosed_iff.mp hc
  rw [← hh] at he ⊢
  have hsub : (Y : Set B.X) ⊆ Z := hds.minimal Z hZ
    ((hq.and he).mono fun t h => show a t ∈ Z from h.1 ▸ h.2)
  exact eq_univ_of_forall fun x => hsub x.property.2

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Projection from a smooth piece -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B C : ModelObj} {Y : Subvariety B.X}

theorem closure_projected_range {f : B.X → C.X} (hf : B.M.RegularInCharts C.M f)
    (S : SmoothPiece B Y) : closure (range (f ∘ S.val)) = (hf.imageClosure Y : Set C.X) := by
  rw [range_comp]
  change closure (f '' range S.val) = closure (f '' (Y : Set B.X))
  rw [← S.closure_range]
  exact (closure_mono (image_mono subset_closure)).antisymm
    (closure_minimal (image_closure_subset_closure_image hf.continuous) isClosed_closure)

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Realizing the algebraic locus of an accumulating sample by a plot

Choose the smallest Zariski-closed set carrying the ultrafilter.
Monomialize its local holomorphic equations and lift the ultrafilter.
On the chosen face each equation vanishes identically.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter ComplexGerms TopologicalSpace
open scoped Topology
noncomputable section

variable {B : ModelObj} {d : ℕ} {k : Vec d → B.X} {F : Ultrafilter (Vec d)}

private theorem realize_closed (hF : (F : Filter _) ≤ 𝓝 (0 : Vec d))
    (hk : B.M.Plot k) {D : Set B.X} (hc : IsClosed D) (hd : k ⁻¹' D ∈ F) :
    ∃ (e : ℕ) (s : Vec e → Vec d), AnalyticAt ℂ s 0 ∧ s 0 = 0 ∧
      (F : Filter _) ≤ map s (𝓝 0) ∧ ∀ᶠ u in 𝓝 0, k (s u) ∈ D := by
  classical
  obtain ⟨A, ha, he⟩ := (B.M.chartAnalyticSet_of_isClosed hc).plot_analytic hk
  obtain ⟨e, s, _, hs, h0, hm, hv⟩ := ArcResolution.resolves hF A ha
  have hh (f) (hf : f ∈ A) : ∀ᶠ u in 𝓝 0, f (s u) = 0 := by
    rcases hv f hf with h | h
    · exact h
    have hne : ∀ᶠ u in (F : Filter _), f u ≠ 0 := hm (eventually_nhdsWithin_iff.mpr h)
    obtain ⟨_, hi, hi', hn⟩ := ((he.filter_mono hF).and
      ((show ∀ᶠ u in (F : Filter _), k u ∈ D from hd).and hne)).exists
    exact (hn (hi.mp hi' f hf)).elim
  refine ⟨e, s, hs, h0, hm.trans (map_mono nhdsWithin_le_nhds), ?_⟩
  have ht : Tendsto s (𝓝 0) (𝓝 0) := h0 ▸ hs.continuousAt.tendsto
  filter_upwards [ht.eventually he, (eventually_all_finset A).mpr hh] with t ht' hz
  exact ht'.mpr hz

/-- After analytic reparametrization, the germ and every large sample
inside its locus have the same Zariski closure. -/
theorem dense_sample (hk : B.M.Plot k) (hF : (F : Filter _) ≤ 𝓝 (0 : Vec d)) :
    ∃ (e : ℕ) (s : Vec e → Vec d) (G : Ultrafilter (Vec e)) (Z : Subvariety B.X),
      AnalyticAt ℂ s 0 ∧ s 0 = 0 ∧ (G : Filter _) ≤ 𝓝 (0 : Vec e) ∧
      map s (G : Filter _) = F ∧ B.M.Plot (k ∘ s) ∧ Locus (k ∘ s) Z ∧
      ∀ U ∈ (G : Filter (Vec e)), (Z : Set B.X) ⊆ closure ((k ∘ s) '' U) := by
  letI := B.M.noetherian
  let T := {C : Closeds B.X | k ⁻¹' (C : Set B.X) ∈ F}
  obtain ⟨D, hd, hmin⟩ := wellFounded_lt.has_min T ⟨⟨univ, isClosed_univ⟩, univ_mem⟩
  obtain ⟨e, s, hs, h0, hm, hh⟩ := realize_closed hF hk D.isClosed hd
  obtain ⟨G, hG, he⟩ := Resolution.lift_ultra hm
  have hks : B.M.Plot (k ∘ s) := ProjectiveModel.Plot.comp_at (by simpa only [h0, zero_add] using hk) hs
  obtain ⟨Z, hz⟩ := exists_locus hks
  refine ⟨e, s, G, Z, hs, h0, hG, he, hks, hz, fun U hU => ?_⟩
  let L := closure ((k ∘ s) '' U)
  have hl : k ⁻¹' L ∈ (F : Filter _) := by
    rw [← he]
    change (k ∘ s) ⁻¹' L ∈ (G : Filter _)
    exact Filter.mem_of_superset hU fun u hu => subset_closure (mem_image_of_mem _ hu)
  let C : Closeds B.X := ⟨(D : Set B.X) ∩ L, D.isClosed.inter isClosed_closure⟩
  have hsub : C ≤ D := inter_subset_left
  have heq : C = D := by
    by_contra hn
    exact hmin C (inter_mem hd hl) (lt_of_le_of_ne hsub hn)
  exact fun _ h => (heq.ge (hz.minimal _ D.isClosed hh h)).2

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Sampling and recentering a one-dimensional germ

An accumulating sample has the same Zariski closure as the germ.
Unless the germ is constant, every sufficiently small nonzero translation
is immersive at its center.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter
open scoped Topology

private theorem isolated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Vec 1 → E} (h : AnalyticAt ℂ f 0) :
    (∀ᶠ t in 𝓝 0, f t = 0) ∨ ∀ᶠ t in 𝓝[≠] 0, f t ≠ 0 := by
  let a : ℂ → Vec 1 := fun z _ => z
  let b : Vec 1 → ℂ := fun t => t 0
  have he (t) : a (b t) = t := by ext i; fin_cases i; rfl
  have ha : AnalyticAt ℂ a 0 := analyticAt_pi_iff.mpr fun _ => analyticAt_id
  have hb : Tendsto b (𝓝 0) (𝓝 0) := (continuous_apply _).tendsto _
  rcases (h.comp_of_eq ha rfl).eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    simpa only [Function.comp_apply, he] using hb.eventually h
  have ht : Tendsto b (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hb.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht hz =>
      ht ((he t).symm.trans (congrArg a hz))⟩
  right
  simpa only [Function.comp_apply, he] using ht.eventually h

variable {B : ModelObj} {g : Vec 1 → B.X} {Y : Subvariety B.X}

theorem Locus.closure_sample (h : Locus g Y) (hg : B.M.Plot g)
    {l : Filter (Vec 1)} [l.NeBot] (hl : l ≤ 𝓝[≠] 0)
    {S : Set (Vec 1)} (hs : S ∈ l) (hy : g '' S ⊆ Y) :
    closure (g '' S) = (Y : Set B.X) := by
  refine subset_antisymm (closure_minimal hy Y.isClosed) (h.minimal _ isClosed_closure ?_)
  obtain ⟨U, ho, hc, h₀, F, hF, he⟩ := B.M.plot_equations (x := 0) (f := g) (by simpa using hg)
    (isClosed_closure : IsClosed (closure (g '' S)))
  have hu : ∀ᶠ t in 𝓝 0, t ∈ U := ho.mem_nhds h₀
  filter_upwards [hu] with t ht
  refine (he t ht).mpr fun f hf => ?_
  rcases isolated (hF f hf 0 h₀) with hv | hv
  · exact (hF f hf).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc h₀ hv ht
  obtain ⟨v, hv, hu, hs⟩ := ((hv.filter_mono hl).and
    ((hu.filter_mono (hl.trans nhdsWithin_le_nhds)).and hs)).exists
  exact (hv ((he v hu).mp (subset_closure (mem_image_of_mem _ hs)) f hf)).elim

private theorem injective_one {n : ℕ} {L : Vec 1 →L[ℂ] Vec n} (hL : L ≠ 0) : Function.Injective L := by
  have he (v : Vec 1) : v = v 0 • (1 : Vec 1) := by ext i; fin_cases i; simp
  have h : L 1 ≠ 0 := by
    intro hz
    apply hL
    apply ContinuousLinearMap.ext
    intro v
    change L v = 0
    rw [he v, map_smul, hz, smul_zero]
  intro u v huv
  have h' : (u-v) 0 • L 1 = 0 := by rw [← map_smul, ← he, map_sub, huv, sub_self]
  exact sub_eq_zero.mp (by rw [he (u-v), (smul_eq_zero.mp h').resolve_right h, zero_smul])

theorem immersive_punctured (hg : B.M.Plot g) (hn : ¬ ∀ᶠ t in 𝓝 0, g t = g 0) :
    ∀ᶠ s in 𝓝[≠] 0, Immersive (B := B) (fun t => g (s+t)) := by
  obtain ⟨j, hj, hf⟩ := hg
  let f := B.M.chart j ∘ g
  rcases isolated hf.fderiv with h | h
  · exfalso
    apply hn
    obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and h)
    filter_upwards [hj, Metric.ball_mem_nhds 0 hε] with t ht hu
    refine B.M.eq_of_chart_eq ht hj.self_of_nhds ?_
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      (fun _ hu => (he hu).1.differentiableAt.differentiableWithinAt) (fun _ hu => (he hu).2)
      hu (Metric.mem_ball_self hε)
  filter_upwards [hj.filter_mono nhdsWithin_le_nhds, h] with s hs hd
  refine ⟨j, by simpa using hs, ?_⟩
  change Function.Injective (fderiv ℂ (fun t => f (s+t)) 0)
  rw [fderiv_comp_add_left, add_zero]
  exact injective_one hd

end ZilberPink.Coordinates.HorizontalDimension

/-! ## The marked flag along a germ -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter Matrix Topology
open scoped Topology
noncomputable section

variable {B : ModelObj} {r e : ℕ} {V : Variation B.M r}

def FlagLift (V : Variation B.M r) (S : B.X → Mat r) (g : Vec e → B.X) : Prop :=
  ∀ᶠ t in 𝓝 0, ∀ p, step V.label (S (g t)) p = step V.label (V.H (g 0) (g t)) p

/-- Recentering requires a constant change of the local Betti marking. -/
theorem FlagLift.recenter {S : B.X → Mat r} {g : Vec e → B.X} (hl : FlagLift V S g) (hg : B.M.Plot g) :
    ∀ᶠ s in 𝓝 0, ∃ D : Mat r, D.det ≠ 0 ∧ FlagLift V (fun y => D * S y) (fun t => g (s + t)) := by
  have hp := hg.eventually_of_near (V.openPatch _ _ (V.covers (g 0)))
  filter_upwards [hl.eventually_nhds, hp.eventually_nhds, hg.eventually_plot] with s hs hp' hh
  let E := V.transition (V.covers (g s)) hp'.self_of_nhds
  have hc := V.locallyConstant (g s) (g 0) (g s) (V.covers (g s)) hp'.self_of_nhds
  have hn := (V.openPatch _ _ (V.covers (g s))).and hc
  have he := hh.eventually_of_near (show B.M.Near (g (s + 0)) _ from (add_zero s).symm ▸ hn)
  have ht : Tendsto (fun t : Vec e => s + t) (𝓝 0) (𝓝 s) := by
    simpa using (continuous_const_add s).tendsto (0 : Vec e)
  refine ⟨E.l, E.det_left_ne_zero, ?_⟩
  unfold FlagLift
  simp only [add_zero]
  filter_upwards [ht.eventually hs, ht.eventually hp', he] with t hs hx hy p
  simp only [add_zero] at hy
  have hd : (V.transition hy.1 hx).l = E.l := congrArg (fun M => M.map (Int.castRingHom ℂ)) hy.2
  have hh (U W : Mat r) : step V.label (U * W) p = U.mulVec '' step V.label W p := columnSpace_mul ..
  rw [← hd, hh, hs p]
  exact V.transition_step hy.1 hx p

end
end ZilberPink.Coordinates.HorizontalDimension
