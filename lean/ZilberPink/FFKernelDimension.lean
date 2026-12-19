import ZilberPink.FFKernel

/-!
# Detecting a common Lie kernel by its dimension

In a smooth base chart a maximal point Lie space attained
arbitrarily close to the center contains all nearby Lie
spaces. Thus kernels of the same dimension must agree in
that chart. The dimension test is independent of the marking.
-/

namespace ZilberPink.Coordinates.Variation

open Set Module

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {x i j : X} {L : Mat r →ₗ[ℂ] Mat s}

theorem ChartProjection.finrank_kernel (h : V.ChartProjection W i j L x) (hi : x ∈ V.patch i) :
    Module.finrank ℂ ↥(V.chartLieSpace hi ⊓ L.ker) = V.dimPointLie x - W.dimPointLie x := by
  have he := Filtered.map_add_kernel L (V.chartLieSpace hi)
  rw [← h.finrank hi, ← V.chart_finrank hi] at he
  change W.dimPointLie x + _ = V.dimPointLie x at he
  omega

variable [IrreducibleSpace X]

theorem LocalFixedHodgeQuotient.kernel_dimension (h : V.LocalFixedHodgeQuotient W)
    (hs : M.Smooth) (x : X) : V.dimPointLie x - W.dimPointLie x = V.data.g (whole X) - W.data.g (whole X) := by
  obtain ⟨i, j, P, K, hn⟩ := h.2 x
  obtain ⟨z, hz, ⟨hp, he⟩, hV, ha⟩ := V.exists_maxima_near hs (Y := whole X) (mem_univ x) hn
  have hW := W.group_of_max_orbit_smooth hs hz (h.quotient.max_of_max hs hz ha)
  obtain ⟨hq, he'⟩ := hn.self
  rw [← hV, ← hW, ← (hq.projection h.1).finrank_kernel hq.1,
    ← (hp.projection h.1).finrank_kernel hp.1, he, he']

theorem LocalHodgeQuotient.fixed_of_kernel_dimension (h : V.LocalHodgeQuotient W) (hs : M.Smooth)
    (hd : ∀ x, M.Near x (fun y => V.dimPointLie y - W.dimPointLie y = V.dimPointLie x - W.dimPointLie x)) :
    V.LocalFixedHodgeQuotient W := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨i, j, P, hp⟩ := h.2 x
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  obtain ⟨ε, _, u, hu, hb, _, hg⟩ := V.exists_generic_local_group A hp.self.1
  let T := V.chartLieSpace (hb u hu).2.1
  have hn := hp.and (hg.and (hd x))
  obtain ⟨z, _, ⟨hz, hzle, hzd⟩, hm, _⟩ := V.exists_maxima_near hs (Y := whole X) (mem_univ x) hn
  have he : V.chartLieSpace hz.1 = T := by
    have hle : V.chartLieSpace hz.1 ≤ T := lieSpace_mono _ _ (hzle (mem_univ z)).2
    apply Submodule.eq_of_le_of_finrank_eq hle
    apply le_antisymm (Submodule.finrank_mono hle)
    rw [show finrank ℂ T = V.dimPointLie (A.g u) from (V.chart_finrank _).symm, ← V.chart_finrank hz.1]
    change V.dimPointLie (A.g u) ≤ V.dimPointLie z
    rw [hm]
    exact (V.group_isGreatest (whole X)).2 ⟨A.g u, mem_univ _, rfl⟩
  refine ⟨i, j, P, V.chartLieSpace hz.1 ⊓ P.l.ker, hn.mono ?_⟩
  rintro y ⟨hy, hyle, hyd⟩
  refine ⟨hy, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rw [he]
    exact inf_le_inf_right _ (lieSpace_mono _ _ (hyle (mem_univ y)).2)
  · rw [(hy.projection h.1).finrank_kernel hy.1, (hz.projection h.1).finrank_kernel hz.1, hyd, hzd]

theorem localFixedHodgeQuotient_iff (hs : M.Smooth) : V.LocalFixedHodgeQuotient W ↔
    V.LocalHodgeQuotient W ∧ ∀ x, V.dimPointLie x - W.dimPointLie x = V.data.g (whole X) - W.data.g (whole X) := by
  refine ⟨fun h => ⟨h.quotient, h.kernel_dimension hs⟩, fun ⟨h, hd⟩ => ?_⟩
  exact h.fixed_of_kernel_dimension hs (fun x => M.near_of_forall x (fun y => (hd y).trans (hd x).symm))

/-- On a subvariety the generic kernel has maximal dimension,
even if the defining matrices are furnished only locally. -/
theorem LocalHodgeQuotient.point_kernel_le (h : V.LocalHodgeQuotient W) (hs : M.Smooth)
    {Y : Subvariety X} (hx : x ∈ (Y : Set X)) :
    V.dimPointLie x - W.dimPointLie x ≤ V.data.g Y - W.data.g Y := by
  obtain ⟨i, j, P, hp⟩ := h.2 x
  have hn : M.Near x (V.ChartProjection W i j P.l) := hp.mono fun _ hq => hq.projection h.1
  obtain ⟨y, hy, hle, _, hg⟩ := exists_generic_projection hs hx hn
  obtain ⟨z, hz, hzi, hq, _, he, ha, hb⟩ := hg _ hp
  rw [← V.group_of_max_orbit_smooth hs hz ha, ← W.group_of_max_orbit_smooth hs hz hb,
    ← hn.self.finrank_kernel hp.self.1, ← hq.finrank_kernel hzi, he]
  exact Submodule.finrank_mono (inf_le_inf_right _ (lieSpace_mono _ _ hle))

/-- It suffices that the point Lie kernels have dimension at least
the generic difference. In particular one may prove this by finding
independent omitted directions in each kernel. -/
theorem LocalHodgeQuotient.fixed_of_kernel_lower_bound (h : V.LocalHodgeQuotient W) (hs : M.Smooth)
    (hd : ∀ x, V.data.g (whole X) - W.data.g (whole X) ≤ V.dimPointLie x - W.dimPointLie x) :
    V.LocalFixedHodgeQuotient W :=
  (localFixedHodgeQuotient_iff hs).mpr
    ⟨h, fun x => le_antisymm (h.point_kernel_le hs (Y := whole X) (mem_univ x)) (hd x)⟩

end ZilberPink.Coordinates.Variation
