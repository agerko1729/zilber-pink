import ZilberPink.SpinSweepRanks
import ZilberPink.SpinFullCurve
import ZilberPink.FrickeCartanTests
import ZilberPink.AAJMoving

/-!
# Replacing a factor by a ternary moving adjoint

Lattice rank at most three suffices. For larger systems the
relevant bound concerns the dimension of algebraic monodromy.
-/

namespace ZilberPink.Coordinates.SpinSweep

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ}

def Ternary (U : WeightedVariation B.M 0) : Prop :=
  U.r = 3 ∧ 0 < U.V.data.p (whole B.X)

def SmallMoving (U : WeightedVariation B.M w) : Prop :=
  0 < U.V.data.p (whole B.X) → ∃ z, U.V.monodromyDimension z ≤ 5

theorem smallMoving_of_rank (U : WeightedVariation B.M w) (h : 0 < U.V.data.p (whole B.X) → U.r ≤ 3) :
    SmallMoving U := by
  intro hp
  let z := Classical.arbitrary B.X
  refine ⟨z,?_⟩
  rcases (h hp).lt_or_eq with hr | hr
  · obtain ⟨D⟩ := U.V.exists_monodromySplit_smooth B.smooth z
    have hh := B.moving_rank_le U D
    have hl : U.r * U.r ≤ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
    rw [D.rank_eq] at hh
    omega
  cases U with
  | mk r V hw =>
    change r = 3 at hr
    subst r
    change V.monodromyDimension z ≤ 5
    rw [V.monodromyDimension_three_any_weight B.smooth hp z]
    decide

theorem SmallMoving.exists_split {U : WeightedVariation B.M w} (hu : SmallMoving U)
    (hp : 0 < U.V.data.p (whole B.X)) :
    ∃ (z : B.X) (D : U.V.MonodromySplit B.smooth z), Ternary D.moving.weighted := by
  obtain ⟨z,hz⟩ := hu hp
  obtain ⟨D⟩ := U.V.exists_monodromySplit_smooth B.smooth z
  have hd := U.V.monodromy_dimensions B.smooth z
  have hl := U.V.monodromyDimension_ge_three B.smooth hp z
  refine ⟨z,D,?_,?_⟩
  · change D.s = 3
    rw [D.rank_eq]
    omega
  change 0 < D.moving.variation.data.p (whole B.X)
  rwa [D.moving_period]

theorem ternary_of_low_rank (U : WeightedVariation B.M w) (hr : U.r ≤ 3) (hp : 0 < U.V.data.p (whole B.X)) :
    ∃ A : WeightedVariation B.M 0, Ternary A ∧ Preserves U A := by
  obtain ⟨z,D,hD⟩ := (smallMoving_of_rank U (fun _ => hr)).exists_split hp
  have ha := U.V.domain_le_one_low_rank hr (whole B.X)
  exact ⟨D.moving.weighted,hD,Preserves.moving D (by omega)⟩

theorem ternary_list (L : List (WeightedVariation B.M w))
    (h : ∀ U ∈ L, U.r ≤ 3 ∧ 0 < U.V.data.p (whole B.X)) :
    ∃ K : List (WeightedVariation B.M 0), (∀ A ∈ K, Ternary A) ∧ Preserves (sum L) (sum K) := by
  induction L with
  | nil =>
    exact ⟨[],by simp,Preserves.of_both (representation_empty _ _) (representation_empty _ _)⟩
  | cons U L ih =>
    obtain ⟨K,hK,hL⟩ := ih fun A hA => h A (List.mem_cons_of_mem _ hA)
    obtain ⟨hr,hp⟩ := h U (List.mem_cons_self ..)
    obtain ⟨A,hA,he⟩ := ternary_of_low_rank U hr hp
    exact ⟨A::K,by simp only [List.forall_mem_cons];exact ⟨hA,hK⟩,he.plus hL⟩

end
end ZilberPink.Coordinates.SpinSweep
