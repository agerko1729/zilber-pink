import ZilberPink.JointGrowthLists
import ZilberPink.AAJMoving

/-!
# Growth under representations and removal of period-zero summands
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w v : ℤ} {W : WeightedVariation B.M w} {V : WeightedVariation B.M v}

theorem samples_representation (h : W.V.LocalHodgeRepresentation V.V) (L : List B.X) :
    (samples W L).V.LocalHodgeRepresentation (samples V L).V := by
  induction L with
  | nil => exact representation_empty _ _
  | cons x L ih => exact representation_plus ih (representation_freeze h x)

theorem size_of_representation (h : W.V.LocalHodgeRepresentation V.V)
    (he : ∀ x, W.V.pointOrbitRank x = V.V.pointOrbitRank x) (L : List B.X) : size W L = size V L := by
  let y := Classical.arbitrary B.X
  induction L with
  | nil =>
    have hz {t : ℤ} : (empty B.M t).V.pointOrbitRank y = 0 := by
      apply Filtered.rank_eq_zero_of_le
      intro T _
      rw [Subsingleton.elim (α := Mat 0) T 0]
      exact Submodule.zero_mem _
    exact hz.trans hz.symm
  | cons x L ih =>
    exact point_rank_plus_of_representation (samples_representation h L) (representation_freeze h x) y ih (he x)

theorem slope_eq_of_size {S : Set B.X} (hs : S.Nonempty)
    (he : ∀ L, (∀ x ∈ L, x ∈ S) → size W L = size V L) : slope W S = slope V S := by
  have hk (k : ℤ) : k ≤ slope W S ↔ k ≤ slope V S := by
    rw [slope_iff_lists _ _ hs, slope_iff_lists _ _ hs]
    constructor
    · intro h n
      obtain ⟨L,hl,hL,ht⟩ := h n
      exact ⟨L,hl,hL,ht.trans_eq (he L hL)⟩
    intro h n
    obtain ⟨L,hl,hL,ht⟩ := h n
    exact ⟨L,hl,hL,ht.trans_eq (he L hL).symm⟩
  exact le_antisymm ((hk _).mp le_rfl) ((hk _).mpr le_rfl)

theorem slope_le_of_size {S : Set B.X} (hs : S.Nonempty) (c : ℤ)
    (he : ∀ L, (∀ x ∈ L, x ∈ S) → size W L ≤ size V L + c) : slope W S ≤ slope V S := by
  by_contra! hk
  obtain ⟨a,ha⟩ := size_le V S hs
  let n := (a+c).toNat + 1
  obtain ⟨L,hl,hL,ht⟩ := (slope_iff_lists W S hs _).mp le_rfl n
  have hu := ha L hL
  have hv := he L hL
  rw [hl] at hu
  have hr := mul_le_mul_of_nonneg_left (show slope V S + 1 ≤ slope W S by omega)
    (show 0 ≤ (n:ℤ) from Int.natCast_nonneg _)
  rw [mul_add,mul_one] at hr
  omega

theorem slope_le_of_representation (h : W.V.LocalHodgeRepresentation V.V) {S : Set B.X} (hs : S.Nonempty) :
    slope V S ≤ slope W S := by
  apply slope_le_of_size hs 0
  intro L _
  rw [add_zero,← samples_domain V L (whole B.X),← samples_domain W L (whole B.X)]
  exact (samples_representation h L).orbit_le _

end
end ZilberPink.Coordinates.JointGrowth
