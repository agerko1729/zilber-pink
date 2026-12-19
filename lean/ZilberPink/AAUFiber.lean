import ZilberPink.AAUDimension
import ZilberPink.AAETangent
import ZilberPink.AASIsolated

/-!
# Isolated projected fibers

Use analytic coordinates on both prime loci. An isolated fiber
on the full locus gives an isolated fiber between the charts.
-/

namespace ZilberPink.Precision

open Filter Set Coordinates Separation PrimeChart MvPolynomial Locus
open scoped Topology
noncomputable section

variable {m n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {z : ℕ → Vec m}


theorem Locus.MaximalSystem.dim_le_of_isolated {i : Fin n ↪ Fin m}
    (G : MaximalSystem L u z) (N : MaximalSystem L u (fun a => z a ∘ i))
    (hu : Tendsto u (L : Filter ℕ) atTop)
    (hi : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ y in 𝓝 (z a),
      y ∈ PrimeChart.locus (G.prime a) → y ∘ i = z a ∘ i → y = z a) :
    dimension G.s ≤ dimension N.s := by
  have hp := N.exact_projection_mem G i hu (.of_forall fun _ => rfl)
  obtain ⟨a,hg,hn,hi,hp⟩ := (G.system.zero.and (N.system.zero.and (hi.and hp))).exists
  let C := G.chart a
  let D := N.chart a
  let f := selectMap i ∘ C.c
  have hf : AnalyticAt ℂ f 0 := ((selectMap i).analyticAt _).comp C.analytic
  have h₀ : f 0 = z a ∘ i := congrArg (selectMap i) C.center
  have ht : Tendsto f (𝓝 0) (𝓝 (z a ∘ i)) := h₀ ▸ hf.continuousAt.tendsto
  have hc : Tendsto C.c (𝓝 0) (𝓝 (z a)) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  apply dim_le_of_isolated_fiber (D.back.comp_of_eq hf h₀)
  filter_upwards [C.eventually_locus hg,hc.eventually hi,ht.eventually D.recovers,C.equation]
    with t hG hi hr he h
  have hN : f t ∈ PrimeChart.locus (N.prime a) :=
    fun q hq => (eval_rename i (C.c t) q).symm.trans (hG _ (hp q hq))
  have hr' : D.c (D.q (f t)) = f t := hr (fun j hj =>
    sub_eq_zero.mpr ((hN _ (D.row_mem hn hj)).trans (hn j hj).symm))
  change D.q (f t) = D.q (f 0) at h
  rw [h,h₀,D.zero,D.center] at hr'
  have hh : C.c t = z a := hi hG hr'.symm
  rw [hh] at he
  apply directions_injective G.s
  rw [map_zero]
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

end
end ZilberPink.Precision
