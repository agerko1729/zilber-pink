import ZilberPink.BKUFiberBranchFinite
import ZilberPink.BKUFiberBranchAdditive

/-!
# Detecting the coordinate losses on the original factors

When monodromy contributes the full orbit dimension on the
second factor, freezing the first introduces precisely the
loss on that first factor. The symmetric statement holds
when monodromy contributes the full first orbit dimension.
-/

namespace ZilberPink.Coordinates

open AffineLine DualLie Set
noncomputable section
variable {P Q : Finset ℂ}

namespace Variation
open FiberBranch

variable {r s : ℕ} (V : Variation (model P) r) (W : Variation (model Q) s) (hw : W.weight = V.weight)

theorem vertical_rank_of_monodromy (hW : W.OrbitFromMonodromy) (x : Space P) :
    (V.productSum W hw).data.a (vertical Q x) = V.pointOrbitRank x + W.data.a (whole _) := by
  let C := V.pullback ((model Q).regular_const (model P) x)
  rw [← verticalSlice_rank]
  change (W.directSum C hw).data.a (whole _) = _
  exact (directSum_rank_comm (B:=ClosedFamily.plane Q) W C hw.symm _).symm.trans
    (frozen_sum_rank (A:=ClosedFamily.plane P) (B:=ClosedFamily.plane Q) W V hw.symm hW x)

theorem horizontal_rank_of_monodromy (hV : V.OrbitFromMonodromy) (y : Space Q) :
    (V.productSum W hw).data.a (horizontal P y) = W.pointOrbitRank y + V.data.a (whole _) := by
  rw [← horizontalSlice_rank]
  exact frozen_sum_rank (A:=ClosedFamily.plane Q) (B:=ClosedFamily.plane P) V W hw hV y

theorem product_rank_of_monodromy (h : V.OrbitFromMonodromy ∨ W.OrbitFromMonodromy) :
    (V.productSum W hw).data.a (whole _) = V.data.a (whole _) + W.data.a (whole _) := by
  let U := V.productSum W hw
  apply le_antisymm
  · obtain ⟨z,_,hz⟩ := (U.domain_isGreatest (whole _)).1
    rw [←hz]
    rcases h with h | h
    · have hv : U.pointOrbitRank z ≤ U.data.a (horizontal P z.snd) :=
        (U.domain_isGreatest _).2 ⟨z,⟨mem_univ _,rfl⟩,rfl⟩
      rw [V.horizontal_rank_of_monodromy W hw h] at hv
      have hy := (W.domain_isGreatest (whole _)).2 ⟨z.snd,mem_univ _,rfl⟩
      omega
    have hv : U.pointOrbitRank z ≤ U.data.a (vertical Q z.fst) :=
      (U.domain_isGreatest _).2 ⟨z,⟨rfl,mem_univ _⟩,rfl⟩
    rw [V.vertical_rank_of_monodromy W hw h] at hv
    have hx := (V.domain_isGreatest (whole _)).2 ⟨z.fst,mem_univ _,rfl⟩
    omega
  rcases h with h | h
  · obtain ⟨y,_,hy⟩ := (W.domain_isGreatest (whole _)).1
    rw [add_comm,←hy,←V.horizontal_rank_of_monodromy W hw h]
    exact U.domain_mono (le_whole _)
  obtain ⟨x,_,hx⟩ := (V.domain_isGreatest (whole _)).1
  rw [←hx,←V.vertical_rank_of_monodromy W hw h]
  exact U.domain_mono (le_whole _)

theorem verticalLosses_eq_of_monodromy (hW : W.OrbitFromMonodromy) :
    (V.productSum W hw).verticalLosses = V.exceptionalPoints := by
  ext x
  simp only [verticalLosses,exceptionalPoints,mem_setOf_eq,V.product_rank_of_monodromy W hw (.inr hW),
    V.vertical_rank_of_monodromy W hw hW]
  omega

theorem horizontalLosses_eq_of_monodromy (hV : V.OrbitFromMonodromy) :
    (V.productSum W hw).horizontalLosses = W.exceptionalPoints := by
  ext y
  simp only [horizontalLosses,exceptionalPoints,mem_setOf_eq,V.product_rank_of_monodromy W hw (.inl hV),
    V.horizontal_rank_of_monodromy W hw hV]
  omega

theorem product_curves_finite_iff_factors (hV : V.OrbitFromMonodromy) (hW : W.OrbitFromMonodromy) :
    (V.productSum W hw).curveLosses.Finite ↔ V.exceptionalPoints.Finite ∧ W.exceptionalPoints.Finite := by
  obtain ⟨x,y,h⟩ := (V.productSum W hw).exists_genericSlices
  obtain ⟨hv,hh⟩ := h.finite_iff (V.coupled_finite W hw)
  rw [V.product_curves_finite_iff_generic W hw h,hv,hh,V.verticalLosses_eq_of_monodromy W hw hW,
    V.horizontalLosses_eq_of_monodromy W hw hV,and_comm]

end Variation
end
end ZilberPink.Coordinates
