import ZilberPink.AASGap

/-!
# Gap under dimension-preserving projections

A gap is the vanishing of every low test whose value
is negligible. A full set of residue-independent
coordinates of the projected point suffices upstairs.
-/

namespace ZilberPink.Precision

open Filter Set Coordinates Separation PrimeChart MvPolynomial Locus
open scoped Topology
noncomputable section

variable {m n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {z : ℕ → Vec m}

theorem Gap.exists_independent (hz : Gap L u g z) (N : MaximalSystem L u z)
    (hu : Tendsto u (L : Filter ℕ) atTop) :
    ∃ j : Fin (dimension N.s) ↪ Fin m, IndependentResidue L u g (fun a => z a ∘ j) := by
  obtain ⟨j,hj,_⟩ := N.exists_low_projection hu
  refine ⟨j,fun p hp hn => ?_⟩
  have h := (hz.select j) p hp hn
  have he : ∀ᶠ a in (L : Filter ℕ), rename j (p a) ∈ (N.prime a).asIdeal := by
    apply (N.low_iff hu (hp.rename j)).mpr
    simpa only [eval_rename] using h
  filter_upwards [hj,he] with a ha ht
  change p a ∈ (PrimeSpectrum.comap (rename j).toRingHom (N.prime a)).asIdeal at ht
  rw [ha] at ht
  exact ht

theorem Gap.lift_of_dimension {i : Fin n ↪ Fin m} (hx : Gap L u g (fun a => z a ∘ i))
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ k, Moderate L u g (fun a => z a k))
    (G : MaximalSystem L u z) (N : MaximalSystem L u (fun a => z a ∘ i))
    (hd : dimension G.s ≤ dimension N.s) : Gap L u g z := by
  obtain ⟨j,hj⟩ := hx.exists_independent N hu.2
  exact G.gap_of_independent hu hm ((Fin.castLEEmb hd).trans (j.trans i)) (hj.select (Fin.castLEEmb hd))

end
end ZilberPink.Precision
