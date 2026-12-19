import ZilberPink.FlagRankClosure
import ZilberPink.SmoothOrbit

/-!
# Specialization of the rank of a fixed space modulo a moving flag

We allow an arbitrary complex space of matrices. The inequality
will be used for the intersection of a marked generic Lie algebra
with the kernel of a projection.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {i x : X}

theorem near_filtered_rank_ge (hs : M.Smooth) (hi : x ∈ V.patch i) (U : Submodule ℂ (Mat r)) :
    M.Near x (fun y => Filtered.rank (parabolicSpace V.label (V.H i x)) U ≤
      Filtered.rank (parabolicSpace V.label (V.H i y)) U) := by
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  have hh : A.g 0 ∈ V.patch i := A.center.symm ▸ hi
  obtain ⟨B, hb⟩ := V.transversality i _ A.g A.plot (A.plot.eventually_of_near (V.openPatch i _ hh))
  let k := Filtered.rank (parabolicSpace V.label (V.H i x)) U
  obtain ⟨E, hE⟩ := exists_filtered_rank_equations V.label U (k - 1)
  have h₀ := hb.flags.self_of_nhds
  have hn : ¬ ∀ p ∈ E, MvPolynomial.eval (fun ij => B 0 ij.1 ij.2) p = 0 := by
    rw [← hE (B 0) h₀.1, parabolicSpace_eq_of_step_eq h₀.2, Function.comp_apply, A.center]
    exact not_le.mpr (sub_lt_self k zero_lt_one)
  push Not at hn
  obtain ⟨p, hp, hn⟩ := hn
  have hc : ContinuousAt (fun t => MvPolynomial.eval (fun ij => B t ij.1 ij.2) p) 0 :=
    p.continuous_eval.continuousAt.comp (continuousAt_pi.mpr fun ij => (hb.analytic ij.1 ij.2).continuousAt)
  apply A.near_of_eventually
  filter_upwards [hb.flags, hc.eventually_ne hn] with t ht he
  have h : ¬ Filtered.rank (parabolicSpace V.label (B t)) U ≤ k - 1 :=
    fun h => he ((hE (B t) ht.1).mp h p hp)
  rw [parabolicSpace_eq_of_step_eq ht.2, Function.comp_apply] at h
  change k ≤ _
  omega

end ZilberPink.Coordinates.Variation
