import ZilberPink.EllipticModularDivisors
import ZilberPink.EllipticModularConclusion

/-!
# Simultaneous CM points for arbitrary elliptic variations on a curve
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates
noncomputable section

variable {S : ModelObj} {k : ℕ} {V : Fin k → Variation S.M 2} (h : ∀ i, (V i).IsElliptic)

theorem ellipticSum_point_zero (x : S.X) :
    (ellipticSum h).V.pointOrbitRank x = 0 ↔ ∀ i, (V i).pointOrbitRank x = 0 := by
  induction k with
  | zero =>
    have ha := ellipticSum_domain_le h S.smooth (whole S.X)
    have hb := ((ellipticSum h).V.domain_isGreatest (whole S.X)).2 ⟨x,mem_univ _,rfl⟩
    have hp : 0 ≤ (ellipticSum h).V.pointOrbitRank x := Filtered.rank_nonneg _ _
    exact iff_of_true (by omega) isEmptyElim
  | succ n ih =>
    have ht (i : Fin n) : (V i.succ).IsElliptic := h i.succ
    have he : ellipticSum h = (h 0).weighted.plus (ellipticSum ht) := by
      unfold ellipticSum joint
      rw [List.ofFn_succ]
      rfl
    rw [he]
    change ((V 0).directSum (ellipticSum ht).V ((h 0).1.trans (ellipticSum ht).weight.symm)).pointOrbitRank x = 0 ↔ _
    rw [Variation.directSum_zero_iff,ih ht,Fin.forall_fin_succ]

theorem ellipticSum_finite_cm_divisors {Y : Subvariety S.X} (ha : 2 ≤ (ellipticSum h).V.data.a Y) :
    {Z : Subvariety S.X | Z ≤ Y ∧ sdim Y ≤ sdim Z + 1 ∧ (ellipticSum h).V.data.a Z = 0}.Finite := by
  obtain ⟨U,hU⟩ := ellipticSum_presentation h S.smooth
  exact finite_zero_divisors_of_modular_ranks U hU ha

theorem ellipticSum_finite_cm_on_curve {Y : Subvariety S.X} (hd : sdim Y ≤ 1)
    (ha : 2 ≤ (ellipticSum h).V.data.a Y) :
    {x ∈ (Y : Set S.X) | ∀ i, (V i).pointOrbitRank x = 0}.Finite := by
  letI := S.M.t1
  have hi : Function.Injective (point : S.X → _) := fun _ _ he =>
    singleton_injective (congrArg (fun Z : Subvariety S.X => (Z : Set S.X)) he)
  refine ((ellipticSum_finite_cm_divisors h ha).preimage hi.injOn).subset ?_
  rintro x ⟨hx,hc⟩
  refine ⟨singleton_subset_iff.mpr hx,?_,?_⟩
  · rw [S.point_dim,zero_add]
    exact hd
  rw [(ellipticSum h).V.domain_point,ellipticSum_point_zero h]
  exact hc

end
end ZilberPink.Legendre.Factors
