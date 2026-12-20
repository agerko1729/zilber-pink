import ZilberPink.ZFFreeze
import ZilberPink.FFFrozen
import ZilberPink.ProductUnfreeze

/-!
# Joint orbit ranks of lists of Hodge fibers

Adding a point places its fiber on the right. The increase
in orbit dimension is the filtered rank of the part of
that fiber's Lie algebra independent of the existing list.
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w)

def samples : List B.X → WeightedVariation B.M w
  | [] => empty B.M w
  | x :: L => (samples L).plus (W.freeze x)

theorem frames (L : List B.X) (x y : B.X) : (samples W L).V.H x x = (samples W L).V.H y y := by
  induction L with
  | nil => rfl
  | cons a L ih => exact congrArg (fun T => HodgeSum.block T (W.V.H a a)) ih

def size (L : List B.X) : ℤ := (samples W L).V.pointOrbitRank (Classical.arbitrary B.X)

theorem size_eq (L : List B.X) (x : B.X) : size W L = (samples W L).V.pointOrbitRank x := by
  let y := Classical.arbitrary B.X
  have he : (samples W L).V.pointLieSpace y = (samples W L).V.pointLieSpace x := by
    ext T
    change T ∈ lie (pointGroup _ _ ((samples W L).V.H y y)) ↔ _
    rw [frames W L y x]
    rfl
  unfold size Variation.pointOrbitRank
  rw [frames W _ _ x,he]

def adjoin (L : List B.X) := (samples W L).plus W

def gain (L : List B.X) (x : B.X) : ℤ := size W (x :: L) - size W L

theorem gain_eq (L : List B.X) (x : B.X) : gain W L x = (adjoin W L).V.pointOrbitRank x - size W L := by
  rw [gain,size_eq _ _ x]
  rfl

theorem gain_rank (L : List B.X) (x : B.X) : gain W L x =
    Filtered.rank (parabolicSpace W.V.label (W.V.H x x)) ((samples W L).axis W x) := by
  rw [gain_eq,size_eq _ _ x]
  exact (samples W L).V.directSum_point_increment W.V ((samples W L).weight.trans W.weight.symm) x

theorem gain_nonneg (L : List B.X) (x : B.X) : 0 ≤ gain W L x := by
  rw [gain_rank]
  exact Filtered.rank_nonneg _ _

theorem gain_le (L : List B.X) (x : B.X) : gain W L x ≤ W.V.pointOrbitRank x := by
  rw [gain_rank]
  exact Filtered.rank_mono _ ((samples W L).axis_le W x)

theorem gain_anti {K L : List B.X} (h : (samples W L).V.LocalHodgeQuotient (samples W K).V) (x : B.X) :
    gain W L x ≤ gain W K x := by
  rw [gain_rank,gain_rank]
  exact Filtered.rank_mono _ (axis_anti W h x)

theorem add_sample (L : List B.X) (x : B.X) : (samples W (x :: L)).V.LocalHodgeQuotient (samples W L).V :=
  (samples W L).V.directSum_quotient_left (W.freeze x).V ((samples W L).weight.trans (W.freeze x).weight.symm)

theorem add_list (K L : List B.X) : (samples W (K ++ L)).V.LocalHodgeQuotient (samples W L).V := by
  induction K with
  | nil => exact Variation.LocalHodgeQuotient.refl _
  | cons x K ih => exact (add_sample W _ x).trans ih

theorem retain_list (K L : List B.X) : (samples W (K ++ L)).V.LocalHodgeQuotient (samples W K).V := by
  induction K with
  | nil =>
    have hh := add_list W L []
    rw [List.append_nil] at hh
    exact hh
  | cons x K ih =>
    exact quotient_plus (U:=samples W (K ++ L)) (U':=samples W K) (W:=W.freeze x) (W':=W.freeze x)
      ih (Variation.LocalHodgeQuotient.refl _)

theorem size_le_append (K L : List B.X) : size W K ≤ size W (K ++ L) := by
  let x := Classical.arbitrary B.X
  have h := (retain_list W K L).representation.orbit_le (point x)
  rw [Variation.domain_point,Variation.domain_point] at h
  exact h

end
end ZilberPink.Coordinates.JointGrowth
