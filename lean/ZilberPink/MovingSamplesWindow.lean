import ZilberPink.PointMotionDisk
import ZilberPink.PointMotionBoundary

/-!
# A full unramified parameter ball through separated centers

The parameter dimension can exceed the dimension of the
sampled member. Every point of that member sufficiently
near the center is recovered by coordinate projection.
-/

/-!
## Distance to low pole and branch equations on the ambient chart

A test meeting the original member properly has no zeros
anywhere in a negligible ball about the chosen sample.
This conclusion does not apply to an equation vanishing
identically on that member.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation Sampling
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}


variable {h : ℝ} {b : ℕ → X} {r : ℕ → ℝ}
    (hb : M.BaseSamples L u h j Z b) (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u h (fun a => M.chart j (b a) i))

include hb hu hm in
theorem BaseSamples.negligible_ball_bounds {q : ℕ → JetRing n} (hq : LowHeight L u q)
    (hr : NegligibleNorm L u h r) {s : ℝ} (hs : h < s) :
    ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ Metric.ball (M.chart j (b a)) (r a),
      ‖eval w (q a)‖ ≤ Real.exp ((u a:ℝ)^s) ∧
        (q a ∉ M.chartIdeal j (Z a : Set X) → Real.exp (-((u a:ℝ)^s)) < ‖eval w (q a)‖) := by
  apply eventually_ball_of_negligible hr
  intro w hw
  have he : ∀ i, Negligible L u h (fun a => M.chart j (b a) i - w a i) := (negligibleNorm_vec hu).mp hw
  have hw' (i) : Moderate L u h (fun a => w a i) := by
    simpa only [sub_sub_cancel] using (hm i).sub hu (he i).moderate
  have he' := (hq.eval hu hm he).2
  have ht := hq.moderate_eval hu hw' s hs
  by_cases hn : ∀ᶠ a in (L : Filter ℕ), ‖eval (w a) (q a)‖ ≤ Real.exp (-((u a:ℝ)^s))
  · have hv : Negligible L u h (fun a => eval (M.chart j (b a)) (q a)) := by
      simpa only [sub_add_cancel] using he'.add hu (show Negligible L u h (fun a => eval (w a) (q a)) from ⟨s,hs,hn⟩)
    exact (ht.and (hb.test q hq hv)).mono fun _ ha => ⟨ha.1,fun h => (h ((M.mem_chartIdeal _ _ _).mpr ha.2)).elim⟩
  exact (ht.and (Ultrafilter.eventually_not.mpr hn)).mono fun _ ha => ⟨ha.1,fun _ => lt_of_not_ge ha.2⟩

include hb hu hm in
theorem BaseSamples.low_poles {F : ℕ → Finset (JetRing n)} (hF : LowHeightList L u F)
    (hr : NegligibleNorm L u h r) {s : ℝ} (hs : h < s) :
    ∀ᶠ a in (L : Filter ℕ), ∀ q ∈ F a, ∀ w ∈ Metric.ball (M.chart j (b a)) (r a),
      ‖eval w q‖ ≤ Real.exp ((u a:ℝ)^s) ∧
        (q ∉ M.chartIdeal j (Z a : Set X) → Real.exp (-((u a:ℝ)^s)) < ‖eval w q‖) := by
  apply hF.eventually_all
  exact fun q hq _ => hb.negligible_ball_bounds hu hm hq hr hs


end
end ZilberPink.Coordinates.ProjectiveModel

/-! ## Choosing the parameter ball -/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation Sampling
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}


open Metric Locus

structure SampleWindow (M : ProjectiveModel X n) (L : Ultrafilter ℕ) (u : ℕ → ℕ)
    (κ : ℝ) (j : Fin n) (Z : ℕ → Subvariety X) (b : ℕ → X) where
  dim : ℕ
  π : Fin dim ↪ Fin n
  f : ℕ → Vec dim → X
  spec : ∀ᶠ a in (L : Filter ℕ),
    let x := M.chart j (b a)
    let R := fineRadius u κ a
    f a (x ∘ π) = b a ∧
    (∀ t ∈ ball (x ∘ π) R, M.rep (f a t) j ≠ 0 ∧ AnalyticAt ℂ (M.chart j ∘ f a) t ∧
      M.chart j (f a t) ∘ π = t ∧ dist (M.chart j (f a t)) x ≤ 2*dim*R) ∧
    ∀ y ∈ (Z a : Set X), M.rep y j ≠ 0 → dist (M.chart j y) x < R → f a (M.chart j y ∘ π) = y

variable {κ h : ℝ} {b : ℕ → X}

private theorem projection_le {d : ℕ} (i : Fin d → Fin n) (v w : Vec n) :
    dist (v ∘ i) (w ∘ i) ≤ dist v w := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => norm_le_pi_norm (v-w) (i k)

def SampleWindow.region (W : M.SampleWindow L u κ j Z b) (a : ℕ) : Set (Vec W.dim) :=
  ball (M.chart j (b a) ∘ W.π) (fineRadius u κ a)

theorem SampleWindow.mem_region (W : M.SampleWindow L u κ j Z b) {a : ℕ} {y : X}
    (hy : dist (M.chart j y) (M.chart j (b a)) < fineRadius u κ a) :
    M.chart j y ∘ W.π ∈ W.region a :=
  mem_ball.mpr ((projection_le _ _ _).trans_lt hy)

variable [IrreducibleSpace X]

theorem BaseSamples.exists_window (hb : M.BaseSamples L u h j Z b) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u h (fun a => M.chart j (b a) i))
    (hk : h < κ) : Nonempty (M.SampleWindow L u κ j Z b) := by
  classical
  obtain ⟨a,ha⟩ := hb.mem.exists
  have hj : ∃ x ∈ (whole X : Set X), M.rep x j ≠ 0 := ⟨_,mem_univ _,ha.2⟩
  obtain ⟨B⟩ := hb.exists_locus hu.2
  let N := B.N
  let d := dimension N.s
  obtain ⟨i,hF⟩ := N.exists_fine_sheets hu hm hb.gap
  let x := M.chart j ∘ b
  let R := fineRadius u κ
  let U := fun a => ball (x a ∘ i) (R a)
  let g := fun a t => if h : Nonempty (N.FineSheet a i (R a)) then h.some.lift t else 0
  let f := fun a t => if h : ∃ y, M.rep y j ≠ 0 ∧ M.chart j y = g a t then h.choose else b a
  refine ⟨⟨d,i,f,?_⟩⟩
  have ht := hb.ball_affinePiece hM hu hm hj (negligible_fineRadius hu hk (2*d))
  filter_upwards [hb.mem,hF κ hk,hb.contained N,B.prime_ideal_eq_of_mem hb.mem hu.2 hM,ht]
    with a ha hF hZ hP ht
  let F := hF.some
  have hg (t) : g a t = F.lift t := dif_pos hF
  have hf (t) (hv : t ∈ U a) : M.rep (f a t) j ≠ 0 ∧ M.chart j (f a t) = F.lift t := by
    have hl : F.lift t ∈ PrimeChart.locus (M.chartPrime j (whole X) hj) := by
      intro p hp
      apply F.mem_locus hv p
      change p ∈ (B.N.prime a).asIdeal
      rw [hP,M.mem_chartIdeal]
      exact fun y _ hj' => (M.mem_chartPrime _ _ _ _).mp hp y (mem_univ _) hj'
    have hd := F.displacement hv
    rw [dist_comm] at hd
    obtain ⟨y,_,hy,he⟩ := ht _ hl hd
    have he' : ∃ y, M.rep y j ≠ 0 ∧ M.chart j y = g a t := ⟨y,hy,he.trans (hg t).symm⟩
    rw [show f a t = he'.choose from dif_pos he']
    exact ⟨he'.choose_spec.1,he'.choose_spec.2.trans (hg t)⟩
  have h₀ := hf _ (mem_ball_self F.pos)
  refine ⟨eq_of_chart_eq h₀.1 ha.2 (h₀.2.trans F.center),fun t hv => ?_,fun y hy hyj hd => ?_⟩
  · have hc := hf t hv
    refine ⟨hc.1,(F.analytic _ hv).congr ?_,hc.2.symm ▸ F.projects _ hv,hc.2.symm ▸ F.displacement hv⟩
    exact (isOpen_ball.eventually_mem hv).mono fun t hv => (hf t hv).2.symm
  have hv := hf (M.chart j y ∘ i) (mem_ball.mpr ((projection_le _ _ _).trans_lt hd))
  apply eq_of_chart_eq hv.1 hyj
  refine hv.2.trans (F.recovers _ ?_ ((N.equations_iff a _).mp (hZ hy hyj)))
  apply mem_ball.mpr
  rw [← mul_assoc]
  exact hd.trans_le (le_mul_of_one_le_left F.pos.le (by linarith [Nat.cast_nonneg (α := ℝ) (dimension N.s)]))


end
end ZilberPink.Coordinates.ProjectiveModel
