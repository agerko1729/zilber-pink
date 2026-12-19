import ZilberPink.ZOPrime
import ZilberPink.ZLBridge
import ZilberPink.ZLProject

/-!
# The irreducible affine locus of a residue

The primes of two moderate representatives with gap and equal
residue agree eventually. Projection gives inclusion of the
projected locus in the locus of the smaller tuple.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter MvPolynomial Coordinates Separation
open scoped Topology
noncomputable section

variable {n m : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {x y : ℕ → Vec n} {z : ℕ → Vec m} (N : MaximalSystem L u x)

def prime (a : ℕ) : PrimeChart.Spec n := (N.chart a).prime

theorem low_iff (hu : Tendsto u (L : Filter ℕ) atTop) {q : ℕ → JetRing n} (hq : LowHeight L u q) :
    (∀ᶠ a in (L : Filter ℕ), q a ∈ (N.prime a).asIdeal) ↔ ∀ᶠ a in (L : Filter ℕ), eval (x a) (q a) = 0 :=
  ⟨fun h => h.mono fun a ha => (N.chart a).center_zero ha,N.exactLocus hu q hq⟩

theorem negligible_iff (hu : Tendsto u (L : Filter ℕ) atTop) (hg : Gap L u g x)
    {q : ℕ → JetRing n} (hq : LowHeight L u q) :
    Negligible L u g (fun a => eval (x a) (q a)) ↔ ∀ᶠ a in (L : Filter ℕ), q a ∈ (N.prime a).asIdeal := by
  rw [N.low_iff hu hq]
  exact ⟨hg q hq,fun h => (negligible_zero L u g).congr (h.mono fun _ he => he.symm)⟩

theorem prime_tangent :
    ∀ᶠ a in (L : Filter ℕ), ∀ v, (atPoint (N.p a) (x a)).mulVec v ∈ free N.s ↔
      ∀ q ∈ (N.prime a).asIdeal, fderiv ℂ (fun w => eval w q) (x a) v = 0 :=
  N.system.zero.mono fun a h => (N.chart a).tangent_iff h

theorem projection_mem (G : MaximalSystem L u z) (i : Fin n ↪ Fin m)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ j, Moderate L u g (fun a => x a j)) (hx : Gap L u g x) (hz : Gap L u g z)
    (he : ∀ j, Negligible L u g (fun a => x a j - z a (i j))) :
    ∀ᶠ a in (L : Filter ℕ), ∀ q ∈ (N.prime a).asIdeal, rename i q ∈ (G.prime a).asIdeal := by
  have ht := N.transfer hu hm hx (y := fun a => z a ∘ i) he
  have hc : Continuous (fun w : Vec m => w ∘ i) := continuous_pi fun j => continuous_apply (i j)
  filter_upwards [ht,N.project G i hu hm hz he,N.system.zero] with a ht hp hh q hq
  have hv : ∀ᶠ w in 𝓝 (x a), (∀ j ∈ N.s, eval w (N.p a j) = 0) → eval w q = 0 := by
    filter_upwards [(N.chart a).locus_iff hh] with w hw he
    exact hw.mpr he q hq
  apply ((G.chart a).mem_prime _).mpr
  filter_upwards [hc.continuousAt.tendsto.eventually (ht q hv),hp] with w hw hp he
  rw [eval_rename]
  exact hw (hp he)

private theorem prime_le (G : MaximalSystem L u y)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ j, Moderate L u g (fun a => x a j)) (hx : Gap L u g x) (hy : Gap L u g y)
    (he : ∀ j, Negligible L u g (fun a => x a j - y a j)) :
    ∀ᶠ a in (L : Filter ℕ), N.prime a ≤ G.prime a := by
  filter_upwards [N.projection_mem G (Function.Embedding.refl _) hu hm hx hy he] with a h q hq
  have hr : rename id q ∈ (G.prime a).asIdeal := h q hq
  simpa using hr

theorem eq_of_residue (G : MaximalSystem L u y)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ j, Moderate L u g (fun a => x a j)) (hx : Gap L u g x) (hy : Gap L u g y)
    (he : ∀ j, Negligible L u g (fun a => x a j - y a j)) :
    N.prime =ᶠ[(L : Filter ℕ)] G.prime := by
  have hm' (i) : Moderate L u g (fun a => y a i) := by
    simpa only [sub_sub_cancel] using (hm i).sub hu (he i).moderate
  have he' (i) : Negligible L u g (fun a => y a i - x a i) := by
    simpa only [neg_sub] using (he i).neg
  filter_upwards [N.prime_le G hu hm hx hy he,G.prime_le N hu hm' hy hx he'] with a h h'
  exact le_antisymm h h'

end
end ZilberPink.Precision.Locus.MaximalSystem
