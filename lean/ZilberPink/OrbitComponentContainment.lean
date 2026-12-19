import ZilberPink.OrbitComponentOpen
import ZilberPink.ReachableMotion
import ZilberPink.FineUniform

/-!
# The regular open contains the whole fine sheet
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates Metric Set MvPolynomial Separation
open scoped Topology
noncomputable section

variable {n a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x) {j : Fin (dimension N.s) ↪ Fin n}

theorem region_subset_open (P : Finset (JetRing (n+n))) (f : JetRing n)
    (hf : ∀ v ∈ N.region a P, eval v f ≠ 0) : N.region a P ⊆ (N.chart a).regularOpen f := by
  intro v hv
  refine ⟨hv.2,?_⟩
  rw [map_mul,RingHom.map_det]
  exact mul_ne_zero hv.1.2.1 (hf v hv)

theorem persists_on_fine (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x) (hκ : g < κ)
    {f : ℕ → JetRing n} (hf : LowHeight L u f) (hn : ∀ᶠ a in (L : Filter ℕ), eval (x a) (f a) ≠ 0) :
    ∀ᶠ a in (L : Filter ℕ), ∀ w, N.OverFine κ j a w → eval w (f a) ≠ 0 := by
  apply eventually_on_fine
  intro y hy
  apply Ultrafilter.eventually_not.mpr
  intro he
  obtain ⟨M⟩ := exists_maximalSystem hu.2 y
  have ht := hy.prime hu hm hg hκ M
  have h := (M.low_iff hu.2 hf).mpr he
  have hx := (N.low_iff hu.2 hf).mp ((ht.and h).mono fun _ h => h.1.symm ▸ h.2)
  obtain ⟨_,h,h'⟩ := (hn.and hx).exists
  exact h h'

theorem fine_subset_regularOpen (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x) (hκ : g < κ)
    {f : ℕ → JetRing n} (hf : LowHeight L u f) (hn : ∀ᶠ a in (L : Filter ℕ), eval (x a) (f a) ≠ 0) :
    ∀ᶠ a in (L : Filter ℕ), Nonempty (N.FineSheet a j (fineRadius u κ a)) →
      ∀ R ≤ fineRadius u κ a, ∀ F : N.FineSheet a j R,
        MapsTo F.lift (ball (x a ∘ j) R) ((N.chart a).regularOpen (f a)) := by
  let p := fun a => (jac (N.p a)).det * f a
  have hp : LowHeight L u p := ((N.low_jac hu.2).det hu.2).mul hf hu.2
  have h : ∀ᶠ a in (L : Filter ℕ), eval (x a) (p a) ≠ 0 := by
    filter_upwards [hn] with a hn
    dsimp only [p]
    rw [map_mul,RingHom.map_det]
    exact mul_ne_zero (N.det a) hn
  filter_upwards [N.persists_on_fine (j:=j) hu hm hg hκ hp h] with a ha hF R hR F t ht
  obtain ⟨G⟩ := hF
  refine ⟨F.mem_locus ht,ha _ ⟨G,t,ball_subset_ball hR ht,?_⟩⟩
  have hh := G.recovers (F.lift t) (ball_subset_ball (by gcongr) (F.lift_mem ht)) (F.equations _ ht)
  rw [F.projects _ ht] at hh
  exact hh.symm

end
end ZilberPink.Precision.Locus.MaximalSystem
