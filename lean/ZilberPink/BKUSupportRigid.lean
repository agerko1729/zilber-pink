import ZilberPink.BKUSupportPropagation
import ZilberPink.BKUSupportStationary

/-!
# Rigidity on an invariant summand

The projector need only commute with the generic Hodge group.
The argument allows the remaining loops to permute summands.
-/

namespace ZilberPink.Fuchsian.Realization

open Filter Coordinates AffineLine Matrix CurveSymmetry
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r} {z : Space P}

theorem le_one_of_supported_symmetry (R : Realization V A)
    (hf : FlatForm.Adapted R (fun _ => 1)) (hs : V.FullMonodromyLie (smooth P) z)
    (x : Space P) (E : Mat r) (he : E*E = E) (hc : ∀ T ∈ V.genericGroup x, Commute E T)
    (S : Mat r)
    (h : ∀ᶠ t in 𝓝 (coord x), ∃ c : ℂ,
      R.conjugation x E t * (R.conjugation x S t - c • A t) * R.conjugation x E t ∈ parabolicSpace V.label 1)
    (hn : R.conjugation x (E*S*E) (coord x) ∉ parabolicSpace V.label 1) :
    CurveSymmetry.supportRank V x E ≤ 1 := by
  let U := R.projectedSymmetries x E
  let T := grade V.weight V.label (V.H x x)
  have hl : ∀ᶠ t in 𝓝 (coord x), ∃ c : ℂ,
      R.conjugation x (E*S*E) t - c • R.projected x E t ∈ parabolicSpace V.label 1 := by
    filter_upwards [h,R.conjugation_support x E S] with t ht hp
    obtain ⟨c,ht⟩ := ht
    refine ⟨c,?_⟩
    rw [hp,projected]
    simpa only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc] using ht
  have hS : E*S*E ∈ U := hl.mono fun _ ⟨_,hh⟩ => zero_of_parabolic V.label hh
  have hA : R.projected x E (coord x) ∉ parabolicSpace V.label 1 := by
    intro ha
    obtain ⟨c,hc⟩ := hl.self_of_nhds
    apply hn
    simpa only [sub_add_cancel] using (parabolicSpace V.label 1).add_mem hc ((parabolicSpace V.label 1).smul_mem c ha)
  have hm := R.normalizes_projectedSymmetries x E hs hc
  have ht := (hf.parabolic_iff x _).mpr (projected_grade_parabolic V x E hc)
  have hbr : (E*S*E)*(E*T*E) - (E*T*E)*(E*S*E) ∈ U := by
    have hh : (E*T*E)*(E*S*E) - (E*S*E)*(E*T*E) ∈ U := by
      rw [supported_commutator he (commute_lie hc (grade_generic V x))]
      exact commutator_mem_of_normalizes hm (grade_generic V x) hS
    simpa only [neg_sub] using U.neg_mem hh
  have hg := R.projected_symmetry_of_bracket x E hf he hc hA S T hS hn ht hbr
  exact (supportRank_le V x E hc hm hg).trans (R.projected_rank_le_one x E hf hA)

end
end ZilberPink.Fuchsian.Realization
