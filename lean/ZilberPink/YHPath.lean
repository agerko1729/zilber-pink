import ZilberPink.YHFit
import ZilberPink.YDLiftedPath

/-!
# From a path and an equivariant metric to a chain
-/

namespace ZilberPink.Energy.Hermitian

open Set MeasureTheory

variable {F Ω : Type*} [TopologicalSpace Ω] (X : FlatCover F Ω)
    (D : Disk) (p : Ω) (U : Set ℂ) (a : F) (N : ℝ)

structure Generator where
  s : ℝ
  t : ℝ
  path : PathDisks s t
  lift : ℝ → Ω
  cont : ContinuousOn lift (Icc s t)
  proj : ∀ u ∈ Icc s t, X.z (lift u) = (path.D u).center
  start : lift s = p
  finish : lift t = X.deck a p
  initial : path.D s = D
  last : path.D t = D
  subset : ∀ u ∈ Icc s t, (path.D u).region ⊆ U
  cost : 3 * path.cost t + 1 ≤ N

variable {X D p U a N} [Group F] {r : ℕ} {ρ : F →* Mat r}

theorem Generator.chain (B : Generator X D p U a N) (hU : U ⊆ X.base)
    {M : FlatMetric X ρ} {E : ℝ} (hi : IntegrableOn M.baseDensity U) (he : M.total U ≤ E)
    {L : DiskLift X.proj D} (hl : L.lift D.center = p) {P : Chart r} (hP : M.Fits L P) :
    ∃ n : ℕ, n ≤ N ∧ Nonempty (Chain P (ρ a) E n) := by
  obtain ⟨C⟩ := B.path.exists_lifted X.cover le_rfl B.path.le le_rfl B.cont B.proj
    (fun u hu => (B.subset u hu).trans hU)
  choose Q hQ using fun i => M.exists_chart (C.chart i)
  refine ⟨C.last, by linarith only [C.count, B.cost], ⟨Q, ?_, ?_, ?_, ?_⟩⟩
  · refine hP.starts (hQ 0) (by rw [C.start, B.initial]) ?_
    rw [C.center, C.start, B.start, hl]
  · exact fun i h => (hQ i).next (hQ (i + 1)) (C.next i h) (C.overlap i h)
  · intro i _
    rw [(hQ i).energy]
    exact (M.total_mono hi (B.subset _ (C.mem i))).trans he
  · refine hP.closes (hQ C.last) (by rw [C.finish, B.last]) ?_
    rw [C.center, C.finish, B.finish, hl]

end ZilberPink.Energy.Hermitian
