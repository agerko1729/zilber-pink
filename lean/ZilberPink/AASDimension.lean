import ZilberPink.AASBounds
import ZilberPink.AASIsolated
import ZilberPink.AAPProjection

/-!
# Dimension after correcting the coordinates

The projection has isolated central fiber on the exact low
chart. This also handles multiple roots of the equations.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates MvPolynomial Separation
open scoped Topology

variable {n d : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {y : ℕ → Vec n}

theorem dimension_le_of_relations (N : MaximalSystem L u y) (hu : Tendsto u (L : Filter ℕ) atTop)
    (j : Fin d ↪ Fin n)
    (he : ∀ i ∉ Set.range j, ∃ f : ℕ → JetRing (d+1), LowHeight L u f ∧
        ∀ᶠ a in (L : Filter ℕ), specializeHead (f a) (y a ∘ j) ≠ 0 ∧
          eval (Fin.cons (y a i) (y a ∘ j)) (f a) = 0) : dimension N.s ≤ d := by
  have h (i : Fin n) : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ t in 𝓝 0,
      (N.chart a).c t ∘ j = y a ∘ j → (N.chart a).c t i = y a i := by
    by_cases hi : i ∈ Set.range j
    · obtain ⟨k,rfl⟩ := hi
      exact .of_forall fun _ => .of_forall fun _ h => congrFun h k
    let e : Fin (d+1) ↪ Fin n := ⟨Fin.cons i j,Fin.cons_injective_iff.mpr ⟨hi,j.injective⟩⟩
    obtain ⟨f,hf,hr⟩ := he i hi
    have hv (a) (w : Vec n) : eval w (rename e (f a)) =
        eval (Fin.cons (w i) (w ∘ j)) (f a) := by
      rw [eval_rename,show w ∘ e = Fin.cons (w i) (w ∘ j) from Fin.comp_cons ..]
    have hz : ∀ᶠ a in (L : Filter ℕ), eval (y a) (rename e (f a)) = 0 :=
      hr.mono fun a ha => (hv a _).trans ha.2
    filter_upwards [hr,N.exactLocus hu _ (hf.rename e) hz] with a ha hz
    let p := specializeHead (f a) (y a ∘ j)
    have hp : IsClosed ({w | p.IsRoot w} \ {y a i}) :=
      ((Polynomial.finite_setOf_isRoot ha.1).subset Set.diff_subset).isClosed
    have hlim : Tendsto (fun t => (N.chart a).c t i) (𝓝 0) (𝓝 (y a i)) := by
      simpa only [Function.comp_apply,(N.chart a).center] using
        ((continuous_apply i).continuousAt.comp (N.chart a).analytic.continuousAt).tendsto
    filter_upwards [hz,hlim.eventually (hp.isOpen_compl.mem_nhds (by simp))] with t ht hb hj
    change eval ((N.chart a).c t) (rename e (f a)) = 0 at ht
    rw [hv,hj,eval_eq_eval_mv_eval'] at ht
    exact Classical.byContradiction fun hn => hb ⟨ht,hn⟩
  obtain ⟨a,ha⟩ := (eventually_all.mpr h).exists
  let C := N.chart a
  let F := fun t => C.c t ∘ j
  have hF : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp C.analytic (j i)
  apply dim_le_of_isolated_fiber hF
  filter_upwards [eventually_all.mpr ha,C.equation] with t ht he hf
  change C.c t ∘ j = C.c 0 ∘ j at hf
  rw [C.center] at hf
  have h' : C.c t = y a := funext fun i => ht i hf
  rw [h'] at he
  apply directions_injective N.s
  rw [map_zero]
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

end ZilberPink.Precision.Locus.MaximalSystem
