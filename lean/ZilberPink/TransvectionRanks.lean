import ZilberPink.TransvectionLie
import ZilberPink.TransvectionPeriod
import ZilberPink.PeriodOrderMoving

/-!
# A direct sum with orbit dimension two and period dimension one
-/

namespace ZilberPink.Coordinates

open Set HodgeSum Transvection
noncomputable section

theorem Transvection.rank_of_traceless_le (a : Fin 2 → ℤ) (B : Mat 2) {U : Submodule ℂ (Mat 2)}
    (h : traceless 2 ≤ U) :
    Filtered.rank (parabolicSpace a B) U = Filtered.rank (parabolicSpace a B) ⊤ := by
  let F := parabolicSpace a B
  have h₁ : (1 : Mat 2) ∈ F := fun _ _ hv => by rwa [Matrix.one_mulVec]
  have hu : U ⊔ F = ⊤ := by
    refine top_unique fun X _ => ?_
    let T := (X.trace/2) • (1 : Mat 2)
    have ht : X-T ∈ traceless 2 := by
      change (X-T).trace = 0
      simp [T]
    exact Submodule.mem_sup.mpr ⟨X-T,h ht,T,F.smul_mem _ h₁,sub_add_cancel _ _⟩
  change Filtered.rank F U = Filtered.rank F ⊤
  have he := Submodule.finrank_sup_add_finrank_inf_eq U F
  rw [hu] at he
  rw [Filtered.rank,Filtered.rank,top_inf_eq]
  omega

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V W : Variation M 2) (hw : V.weight = W.weight) (hs : M.Smooth) {x y : X}
    (hx : V.HasUnipotentLoop W x) (hy : W.HasUnipotentLoop V y)

include hs hx hy in
theorem independent_unipotent_domain : (V.directSum W hw).data.a (whole X) = 2 := by
  let U := V.directSum W hw
  obtain ⟨z,hz,hm⟩ := (U.domain_isGreatest (whole X)).1
  have hv := (V.directSum_quotient_left W hw).max_of_max hs hz hm
  have he := (V.directSum_quotient_right W hw).max_of_max hs hz hm
  have hg := U.genericGroup_eq_of_max hs (U.group_of_max_orbit_smooth hs hz hm)
  have hL : traceless 2 ≤ V.rightAxis W hw z := by
    intro T hT
    apply (V.mem_rightAxis W hw z T).mpr
    change block (0 : Mat 2) T ∈ lie (U.markedGroup z z)
    rw [← hg]
    apply U.lie_algebraicMonodromy_le hs z
    change block (0 : Mat 2) T ∈ lieSpace (U.rational_algebraicMonodromy z)
    rw [V.independent_unipotent_lie W hw hs hx hy z]
    exact mem_traceBlocks.mpr ⟨(traceless 2).zero_mem,hT⟩
  have hR := V.directSum_point_increment W hw z
  rw [rank_of_traceless_le _ _ hL,← rank_of_traceless_le _ _ (hL.trans (V.rightAxis_le W hw z))] at hR
  change U.pointOrbitRank z - V.pointOrbitRank z = W.pointOrbitRank z at hR
  rw [hm,hv,he,hx.one_domain hs (by decide),hy.one_domain hs (by decide)] at hR
  change U.data.a (whole X) = 2
  omega

theorem independent_unipotent_ranks (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (hx : V.HasUnipotentLoop W x) (hy : W.HasUnipotentLoop V y) (z : X) :
    (V.directSum W hw).monodromyDimension z = 6 ∧ (V.directSum W hw).data.p (whole X) = 1 ∧
      (V.directSum W hw).data.a (whole X) = 2 :=
  ⟨V.independent_unipotent_dimension W hw hs hx hy z,hx.curve_period hw hs hd,
    V.independent_unipotent_domain W hw hs hx hy⟩

theorem independent_unipotent_moving (hs : M.Smooth) (hd : sdim (whole X) ≤ 1)
    (hx : V.HasUnipotentLoop W x) (hy : W.HasUnipotentLoop V y) {z : X}
    (D : (V.directSum W hw).MonodromySplit hs z) :
    D.s = 6 ∧ D.moving.variation.data.p (whole X) = 1 ∧ D.moving.variation.data.a (whole X) = 2 ∧
      D.moving.variation.FullMonodromyLie hs z := by
  let U := V.directSum W hw
  have hh : EndHodge.subspace (derivedSpan (U.genericGroup z)) ≤ D.E.space := by
    rw [V.independent_unipotent_derived W hw hs hx hy z,D.monodromy]
    exact le_rfl
  obtain ⟨hr,hp,ha⟩ := V.independent_unipotent_ranks W hw hs hd hx hy z
  refine ⟨D.rank_eq.trans hr,?_,(U.orbit_of_contains_derived hs z D.moving hh _).trans ha,D.fullLie⟩
  rw [D.moving_period,hp]

end Variation
end
end ZilberPink.Coordinates
