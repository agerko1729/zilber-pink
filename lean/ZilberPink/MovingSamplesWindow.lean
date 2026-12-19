import ZilberPink.PointMotionDisk
import ZilberPink.MovingSamplesPoles

/-!
# A full unramified parameter ball through separated centers

The parameter dimension can exceed the dimension of the
sampled member. Every point of that member sufficiently
near the center is recovered by coordinate projection.
-/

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
