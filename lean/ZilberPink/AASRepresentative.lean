import ZilberPink.AASCorrection
import ZilberPink.AASDimension
import ZilberPink.AASGap

/-!
# Existence of affine representatives with gap

Every moderate tuple has a negligibly close representative
with gap. This works in affine space. It imposes no condition
that the new tuple lie on a given analytic graph.
-/

namespace ZilberPink.Precision

open Filter Coordinates MvPolynomial Separation

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}

theorem exists_gap_representative (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hx : ∀ i, Moderate L u g (fun a => x a i)) :
    ∃ y : ℕ → Vec n, (∀ i, Negligible L u g (fun a => x a i - y a i)) ∧ Gap L u g y := by
  obtain ⟨d,j,y,hj,he,hr⟩ := exists_corrected_tuple hu x
  have hy (i) : Moderate L u g (fun a => y a i) := by
    simpa only [sub_sub_cancel] using (hx i).sub hu (he i).moderate
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu.2 y
  let k := Fin.castLEEmb (N.dimension_le_of_relations hu.2 j hr)
  exact ⟨y,he,N.gap_of_independent hu hy (k.trans j) (hj.select k)⟩

theorem exists_residue_prime (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hx : ∀ i, Moderate L u g (fun a => x a i)) :
    ∃ (y : ℕ → Vec n) (N : Locus.MaximalSystem L u y),
      (∀ i, Negligible L u g (fun a => x a i - y a i)) ∧ Gap L u g y ∧
      ∀ q : ℕ → JetRing n, LowHeight L u q →
        (Negligible L u g (fun a => eval (x a) (q a)) ↔ ∀ᶠ a in (L : Filter ℕ), q a ∈ (N.prime a).asIdeal) := by
  obtain ⟨y,he,hg⟩ := exists_gap_representative hu hx
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu.2 y
  refine ⟨y,N,he,hg,fun q hq => ?_⟩
  have hd := (hq.eval hu hx he).2
  rw [N.low_iff hu.2 hq]
  constructor
  · intro h
    apply hg q hq
    simpa only [sub_sub_cancel] using h.sub hu hd
  intro h
  exact hd.congr (h.mono fun a ha => by simp only [ha,sub_zero])

end ZilberPink.Precision
