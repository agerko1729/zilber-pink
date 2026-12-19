import ZilberPink.AAEOpen

/-!
# Dominance on the exact locus and on the locus of a residue

The contraction of the affine prime is the affine prime of
the projected tuple. The exact statement needs neither
moderateness nor a gap. Both are used to change representatives.
-/

namespace ZilberPink.Precision

open Filter Coordinates MvPolynomial
open scoped Topology

variable {n m : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {z : ℕ → Vec m} {x : ℕ → Vec n}

theorem Gap.select (h : Gap L u g z) (i : Fin n ↪ Fin m) : Gap L u g (fun a => z a ∘ i) := by
  intro q hq hn
  have h' : Negligible L u g (fun a => eval (z a) (rename i (q a))) := by
    simpa only [eval_rename] using hn
  simpa only [eval_rename] using h _ (hq.rename i) h'

namespace Locus.MaximalSystem

variable (G : MaximalSystem L u z) (i : Fin n ↪ Fin m)

theorem exact_projection (N : MaximalSystem L u (fun a => z a ∘ i)) (hu : Tendsto u (L : Filter ℕ) atTop) :
    ∀ᶠ a in (L : Filter ℕ), PrimeSpectrum.comap (rename i).toRingHom (G.prime a) = N.prime a := by
  filter_upwards [N.exact_projection_mem G i hu (.of_forall fun _ => rfl),G.exact_onto i N hu] with a h h'
  refine le_antisymm ?_ h
  intro q hq
  by_contra hn
  obtain ⟨w,⟨hw,hne⟩,hh⟩ := ((PrimeChart.frequently_mem_locus_ne (N.prime a) (N.chart a).center_mem hn).and_eventually
    (h' Set.univ univ_mem)).exists
  obtain ⟨v,_,hv,rfl⟩ := hh hw
  exact hne ((eval_rename _ _ _).symm.trans (hv _ hq))

theorem projection (N : MaximalSystem L u x) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ j, Moderate L u g (fun a => x a j)) (hx : Gap L u g x) (hz : Gap L u g z)
    (he : ∀ j, Negligible L u g (fun a => x a j - z a (i j))) :
    ∀ᶠ a in (L : Filter ℕ), PrimeSpectrum.comap (rename i).toRingHom (G.prime a) = N.prime a ∧
      LocallyOnto i (z a) (G.prime a) (N.prime a) := by
  obtain ⟨A⟩ := exists_maximalSystem hu.2 (fun a => z a ∘ i)
  have h := N.eq_of_residue A hu hm hx (hz.select i) he
  filter_upwards [h,G.exact_projection i A hu.2,G.exact_onto i A hu.2] with a he h₁ h₂
  rw [he]
  exact ⟨h₁,h₂⟩

end Locus.MaximalSystem
end ZilberPink.Precision
