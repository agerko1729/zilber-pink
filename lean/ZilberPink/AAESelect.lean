import ZilberPink.ZOResidue

/-!
# Projection on the exact locus without a gap
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates MvPolynomial
open scoped Topology

variable {n m : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {z : ℕ → Vec m}

theorem exact_projection_mem (N : MaximalSystem L u x) (G : MaximalSystem L u z)
    (i : Fin n ↪ Fin m) (hu : Tendsto u (L : Filter ℕ) atTop) (he : ∀ᶠ a in (L : Filter ℕ), x a = z a ∘ i) :
    ∀ᶠ a in (L : Filter ℕ), ∀ q ∈ (N.prime a).asIdeal, rename i q ∈ (G.prime a).asIdeal := by
  have ht (j) (hj : j ∈ N.s) : ∀ᶠ a in (L : Filter ℕ), rename i (N.p a j) ∈ (G.prime a).asIdeal := by
    apply (G.low_iff hu ((N.system.low j).rename i)).mpr
    filter_upwards [he,N.system.zero] with a he h
    rw [eval_rename,← he]
    exact h j hj
  have hc : Continuous (fun w : Vec m => w ∘ i) := continuous_pi fun j => continuous_apply (i j)
  filter_upwards [(eventually_all_finset N.s).mpr ht,N.system.zero,G.system.zero,he] with a ht hn hg he q hq
  have hy : Tendsto (fun w : Vec m => w ∘ i) (𝓝 (z a)) (𝓝 (x a)) := he.symm ▸ hc.continuousAt.tendsto
  apply ((G.chart a).mem_prime _).mpr
  filter_upwards [hy.eventually ((N.chart a).locus_iff hn),(G.chart a).locus_iff hg] with w hw hm hv
  rw [eval_rename]
  have hG := hm.mpr (fun j hj => (sub_eq_zero.mp (hv j hj)).trans (hg j hj))
  exact hw.mpr (fun j hj => (eval_rename _ _ _).symm.trans (hG _ (ht j hj))) q hq

end ZilberPink.Precision.Locus.MaximalSystem
