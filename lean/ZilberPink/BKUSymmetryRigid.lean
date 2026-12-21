import ZilberPink.BKUSymmetryStationary
import ZilberPink.BKUSymmetryPropagation

/-!
# Rigidity of a curve of flags with full infinitesimal monodromy

A matrix tangent to the curve and moving the central flag would
force the Hodge grading to act tangentially. Commutators with the
grading would then represent every Lie direction modulo the
parabolic. This contradicts orbit dimension at least two.
-/

namespace ZilberPink.Fuchsian.Realization

open Coordinates Filter AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (R : Realization V A) {z : Space P}

theorem symmetries_le_parabolic (hf : FlatForm.Adapted R (fun _ => 1))
    (hs : V.FullMonodromyLie (smooth P) z) (hd : 2 ≤ V.data.a (whole (Space P)))
    (x : Space P) (hn : A (coord x) ∉ parabolicSpace V.label 1) :
    R.symmetries x ≤ parabolicSpace V.label (V.H x x) := by
  let T := grade V.weight V.label (V.H x x)
  have hb := (V.polarized _ _ (V.covers x)).basis
  have hm := R.normalizes_symmetries x
  have ht : T ∈ parabolicSpace V.label (V.H x x) := EndHodge.parabolic_of_commute_grade hb T rfl
  obtain ⟨U,_,hu⟩ := R.symmetry_line x hf hn
  have hr := filtered_rank_le_one_of_line hb hu
  intro S hS
  by_contra hp
  have hh : R.conjugation x S (coord x) ∉ parabolicSpace V.label 1 :=
    fun h => hp ((hf.parabolic_iff x S).mp h)
  have hbr : S*T - T*S ∈ R.symmetries x := by
    have he := commutator_mem_of_normalizes ((hs.generic_le_at x).trans hm) (CurveSymmetry.grade_generic V x) hS
    simpa only [neg_sub] using (R.symmetries x).neg_mem he
  have hg := R.symmetry_of_bracket x hn hS hh ((hf.parabolic_iff x T).mpr ht) hbr
  have he := CurveSymmetry.domain_le_rank V hs x hm hg
  omega

/-- No constant complex matrix can act tangentially along this
flag germ with a nonzero value at its center. -/
theorem symmetry_parabolic_of_full (hf : FlatForm.Adapted R (fun _ => 1))
    (hs : V.FullMonodromyLie (smooth P) z) (hd : 2 ≤ V.data.a (whole (Space P)))
    (x : Space P) (S : Mat r)
    (h : ∀ᶠ t in 𝓝 (coord x), ∃ c : ℂ, R.C x t * S * (R.C x t)⁻¹ - c • A t ∈ parabolicSpace V.label 1) :
    R.C x (coord x) * S * (R.C x (coord x))⁻¹ ∈ parabolicSpace V.label 1 := by
  by_cases hn : A (coord x) ∈ parabolicSpace V.label 1
  · obtain ⟨c,hc⟩ := h.self_of_nhds
    simpa only [sub_add_cancel] using (parabolicSpace V.label 1).add_mem hc ((parabolicSpace V.label 1).smul_mem c hn)
  apply (hf.parabolic_iff x S).mpr
  apply R.symmetries_le_parabolic hf hs hd x hn
  exact h.mono fun _ ⟨_,hc⟩ => CurveSymmetry.zero_of_parabolic V.label hc

end
end ZilberPink.Fuchsian.Realization
