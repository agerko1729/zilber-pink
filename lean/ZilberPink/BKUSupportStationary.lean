import ZilberPink.BKUSupportFrame

/-!
# Nonstationary points of an invariant summand

Positive filtered rank implies that the projected velocity is nowhere
identically zero modulo the filtration. The conclusion concerns a
punctured neighborhood in the local coordinate at the given mark.
-/

namespace ZilberPink.Fuchsian.Realization

open Filter Coordinates AffineLine Matrix CurveSymmetry
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r} {z : Space P}

theorem eventually_supported_nonstationary (R : Realization V A)
    (hf : FlatForm.Adapted R (fun _ => 1)) (hs : V.FullMonodromyLie (smooth P) z)
    (x : Space P) (E : Mat r) (he : E*E = E) (hc : ∀ T ∈ V.genericGroup x, Commute E T)
    (hd : 0 < CurveSymmetry.supportRank V x E) :
    ∀ᶠ t in 𝓝[≠] (coord x), R.conjugation x E t * A t * R.conjugation x E t ∉ parabolicSpace V.label 1 := by
  let F := parabolicSpace V.label 1
  let T := grade V.weight V.label (V.H x x)
  let U := R.stationarySymmetries x
  let L := LinearMap.toContinuousLinearMap (lowerCoordinates V.label 1)
  have ha : AnalyticAt ℂ (L ∘ R.projected x E) (coord x) := (L.analyticAt _).comp (R.analytic_projected x E)
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · have hb : ∀ᶠ t in 𝓝 (coord x), R.supportConnection x E t ∈ F := by
      filter_upwards [h,R.supportConnection_sub x E hf he hc] with t hh hk
      have hp : R.projected x E t ∈ F := (lowerCoordinates_eq_zero_iff V.label 1 _ (by simp)).mp hh
      simpa only [sub_add_cancel] using F.add_mem hk hp
    have hT := (hf.parabolic_iff x _).mpr (projected_grade_parabolic V x E hc)
    have hu : E*T*E ∈ U := parabolic_equation V.label (F := fun _ => 0)
      (R.analytic_conjugation x (E*T*E)) (R.analytic_supportConnection x E) analyticAt_const hT
      hb (Eventually.of_forall fun _ => F.zero_mem)
      ((R.deriv_support x E he T).mono fun t h => h.congr_deriv (add_zero _).symm)
    have hle : U ≤ parabolicSpace V.label (V.H x x) := fun S hS => (hf.parabolic_iff x S).mp hS.self_of_nhds
    have hk := supportRank_le V x E hc ((hs.generic_le_at x).trans (R.normalizes_stationarySymmetries x)) hu
    rw [Filtered.rank_eq_zero_of_le hle] at hk
    exact (hd.not_ge hk).elim
  exact h.mono fun t ht hp => ht ((lowerCoordinates_eq_zero_iff V.label 1 _ (by simp)).mpr hp)

end
end ZilberPink.Fuchsian.Realization
