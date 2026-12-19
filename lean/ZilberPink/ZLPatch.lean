import ZilberPink.ZLConnection
import ZilberPink.ZLLands
import ZilberPink.ArithmeticPatch

/-!
# The affine frame tests in an arithmetic patch
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

theorem eventually_recoversBase :
    ∀ᶠ w in 𝓝 (M.chart L.j x), w ∈ M.affinePiece L.j (whole X) →
      ∃ (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w),
        (D.frameChart h hq).RecoversBase (Fin.castAddEmb (r*r)) L.j := by
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  obtain ⟨U,hU,hr⟩ := L.recovers.in_chart hj
  have ht : Tendsto L.q (𝓝 (M.chart L.j x)) (𝓝 0) := L.origin ▸ L.analytic.continuousAt.tendsto
  have hv : ∀ᶠ w in 𝓝 (M.chart L.j x), w ∈ U := hU
  filter_upwards [hv.eventually_nhds,ht.eventually D.eventually_shift,L.analytic.eventually_analyticAt]
    with w hw hh hq hy
  obtain ⟨y,hy,hj,he⟩ := hy
  have hc : L.g (L.q w) = y := by
    rw [← he]
    exact (hr y hj (he.symm ▸ hw.self_of_nhds) hy).2
  have he' : FrameTuple.base n r (D.lift w) = w := FrameTuple.base_pack _ _
  refine ⟨hh,hq,hh.chart.self_of_nhds,?_,?_⟩
  · change M.chart L.j (L.g (L.q w + 0)) = FrameTuple.base n r (D.lift w)
    rw [add_zero,hc,he,he']
  have ha : Tendsto (FrameTuple.base n r) (𝓝 (D.lift w)) (𝓝 w) := by
    simpa only [he'] using (FrameTuple.analytic_base n r (D.lift w)).continuousAt.tendsto
  filter_upwards [ha.eventually hw] with v hv b hb he
  change M.chart L.j b = FrameTuple.base n r v at he
  change L.g (L.q w + (L.q (FrameTuple.base n r v) - L.q w)) = b
  rw [add_sub_cancel,← he]
  exact (hr b hb (he.symm ▸ hv) (Set.mem_univ _)).2

variable {w : Vec n} (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w)

theorem frameChart_moving : ∀ᶠ y in 𝓝 (D.lift w),
    D.c (L.q w + (L.q (FrameTuple.base n r y) - L.q w)) * (D.frameChart h hq).θ y = FrameTuple.matrix n r y := by
  let F := D.frameChart h hq
  have ht : Tendsto (fun y => L.q (FrameTuple.base n r y) - L.q w) (𝓝 (D.lift w)) (𝓝 0) := by
    have hp := F.projection.continuousAt.tendsto
    rw [F.π₀] at hp
    exact hp
  have hd : (D.c (L.q w + 0)).det ≠ 0 := by simpa only [add_zero] using h.invertible
  filter_upwards [ht.eventually ((analytic_det_frame h.analytic).continuousAt.eventually_ne hd)] with y hy
  exact Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hy)

theorem affineRows {s : Finset (Fin (n+r*r))} {p : PolyField (n+r*r)}
    (C : Locus.Chart s p (D.lift w)) {P : Matrix (Fin n) (Fin (n+r*r)) ℂ}
    (hp : (D.frameChart h hq).Projects s p P)
    (E : BaseDeRham (fun t => M.chart L.j (L.g (L.q w + t)))
      (fun t => D.c (L.q w + t)) (fun t => D.S (L.q w + t)))
    {b : ℕ} {A : Matrix (Fin b) (Fin (n+r*r)) ℂ}
    (hA : ∀ t, A.mulVec t = 0 → FrameTuple.matrix n r t + (∑ i, P.mulVec t i • E.Γ 0 i) * D.c (L.q w) = 0) :
    (D.frameChart h hq).AffineRows s p A P := by
  have hd : (D.c (L.q w + 0)).det ≠ 0 := by simpa only [add_zero] using h.invertible
  refine (D.frameChart h hq).affineRows_of_connection C hp (σ := FrameTuple.matrix n r) E h.analytic
    hd (D.frameChart_moving h hq) ?_
  intro t ht
  have he : derivativeAt (FrameTuple.matrix n r) (D.lift w) t = FrameTuple.matrix n r t := by
    ext i j
    let v := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n+r*r) => ℂ)
      (Fin.natAdd n (finProdFinEquiv (i,j)))
    change fderiv ℂ v (D.lift w) t = v t
    rw [v.fderiv]
  rw [he,show FrameTuple.matrix n r (D.lift w) = D.c (L.q w) from FrameTuple.matrix_pack _ _]
  exact hA t ht

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
