import ZilberPink.FlagMatch
import ZilberPink.MarkedImage
import ZilberPink.PeriodPieces
import ZilberPink.RelationLift

/-!
# Locally realizing a flag germ in the rational period image

There are countably many pieces with analytic frames, and
countably many rational changes of marking. Flag equality
gives polynomial equations on frames. Their pullbacks to the two
parameter spaces are analytic. Only a local holomorphic solution
around some point in each parameter ball is needed.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Metric
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r k : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {Z : Subvariety X}

namespace PeriodPiece

variable (c : V.PeriodPiece Z) {u : Vec c.d}

theorem analyticAt (hu : u ∈ c.U) (i j : Fin r) :
    AnalyticAt ℂ (fun s => c.B s i j) u := by
  have he := (c.frame u hu).analytic i j
  have h : AnalyticAt ℂ (fun t : Vec c.d => t - u) u := analyticAt_id.sub analyticAt_const
  simpa [Function.comp_def] using he.comp_of_eq h (sub_self u)

theorem flags (hu : u ∈ c.U) :
    (c.B u).det ≠ 0 ∧ ∀ p, step V.label (c.B u) p = step V.label (V.H c.i (c.g u)) p := by
  simpa only [Function.comp_apply, add_zero] using (c.frame u hu).flags.self_of_nhds

theorem translated_det (e : RationalChange r) (hu : u ∈ c.U) : (e.l * c.B u).det ≠ 0 := by
  rw [Matrix.det_mul]
  exact mul_ne_zero e.det_left_ne_zero (c.flags hu).1

theorem translated_step (e : RationalChange r) (hu : u ∈ c.U) (p : ℤ) :
    step V.label (e.l * c.B u) p = e.l.mulVec '' step V.label (V.H c.i (c.g u)) p :=
  (columnSpace_mul _ _ _).trans (congrArg (e.l.mulVec '' ·) ((c.flags hu).2 p))

end PeriodPiece

variable [IrreducibleSpace X] (V) {F : Vec k → Mat r}

private theorem lift_on_piece {W : Set (Vec k)} (hw : IsOpen W) (hn : W.Nonempty)
    (hf : ∀ t ∈ W, ∀ i j, AnalyticAt ℂ (fun v => F v i j) t)
    (hm : MapsTo F W (V.rationalImage Z)) :
    ∃ t ∈ W, ∃ (c : V.PeriodPiece Z) (e : RationalChange r) (q : Vec k → Vec c.d),
      AnalyticAt ℂ q t ∧ ∀ᶠ s in 𝓝 t, q s ∈ c.U ∧
        ∀ p, step V.label (F s) p = e.l.mulVec '' step V.label (V.H c.i (c.g (q s))) p := by
  obtain ⟨C, hc, hC⟩ := V.countable_period_pieces Z
  letI := hc.to_subtype
  let I := C × RationalChange r
  let D (i : I) := i.1.val.d
  let U (i : I) := i.1.val.U
  let H (i : I) (s : Vec k × Vec (D i)) := flagMatch V.label (F s.1) (i.2.l * i.1.val.B s.2)
  have hH (i : I) : AnalyticOnNhd ℂ (H i) (W ×ˢ U i) := by
    intro v hv
    refine analyticAt_flagMatch _ (fun l j => (hf _ hv.1 l j).comp analyticAt_fst) ?_
    intro l j
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun a _ =>
      analyticAt_const.mul ((i.1.val.analyticAt hv.2 a j).comp analyticAt_snd)
  have he (t : Vec k) (ht : t ∈ W) : ∃ i, ∃ u ∈ U i, H i (t, u) = 0 := by
    obtain ⟨hdet, x, hx, e, he⟩ := hm ht
    obtain ⟨c, hci, u, hu, rfl⟩ := hC x hx
    let b := V.transition (V.covers (c.g u)) (c.marked u hu)
    let i : I := (⟨c, hci⟩, e.comp b)
    refine ⟨i, u, hu, (flagMatch_eq_zero _ hdet (c.translated_det (e.comp b) hu)).mpr ?_⟩
    intro p
    rw [c.translated_step _ hu, RationalChange.comp_image, V.transition_step, he]
  obtain ⟨t, ht, i, q, hq, heq⟩ :=
    lift_analytic_relation hw hn (fun i : I => i.1.val.isOpen) hH he
  refine ⟨t, ht, i.1, i.2, q, hq, ?_⟩
  filter_upwards [heq, hw.mem_nhds ht] with s hs hsw
  have hh := (flagMatch_eq_zero _ (hm hsw).1 (i.1.val.translated_det i.2 hs.1)).mp hs.2
  exact ⟨hs.1, fun p => (hh p).trans (i.1.val.translated_step i.2 hs.1 p)⟩

/-- The change of marking and the plot are fixed on each resulting
germ. It is unnecessary to choose them at the original center. -/
theorem frequently_lift_rationalImage (hf : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (hm : ∀ᶠ t in 𝓝 0, F t ∈ V.rationalImage Z) :
    ∃ᶠ t in 𝓝 0, ∃ (g : Vec k → X) (i : X) (e : RationalChange r), M.Plot g ∧
      ∀ᶠ s in 𝓝 0, g s ∈ (Z : Set X) ∧ g s ∈ V.patch i ∧
        ∀ p, step V.label (F (t + s)) p = e.l.mulVec '' step V.label (V.H i (g s)) p := by
  intro hn
  have ha : ∀ᶠ t in 𝓝 0, ∀ i j, AnalyticAt ℂ (fun s => F s i j) t :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hf i j).eventually_analyticAt
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (ha.and (hm.and hn))
  obtain ⟨t, ht, c, e, q, hq, hh⟩ := V.lift_on_piece isOpen_ball ⟨0, mem_ball_self hε⟩
    (fun _ h => (he h).1) (fun _ h => (he h).2.1)
  let b := fun s => t + s
  have hb : AnalyticAt ℂ b 0 := analyticAt_const.add analyticAt_id
  have hz : b 0 = t := add_zero t
  have hbt : Tendsto b (𝓝 0) (𝓝 t) := by simpa only [hz] using hb.continuousAt.tendsto
  have hu : (q ∘ b) 0 ∈ c.U := by rw [Function.comp_apply, hz]; exact hh.self_of_nhds.1
  apply (he ht).2.2
  refine ⟨c.g ∘ (q ∘ b), c.i, e, ProjectiveModel.Plot.comp_at (c.plot _ hu) (hq.comp_of_eq hb hz), ?_⟩
  exact (hbt.eventually hh).mono fun _ hs => ⟨c.lands _ hs.1, c.marked _ hs.1, hs.2⟩

end ZilberPink.Coordinates.Variation
