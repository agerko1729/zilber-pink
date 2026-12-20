import ZilberPink.PairGainIdeals
import ZilberPink.FFFrozen

/-!
# The two projection kernels in the joint point Lie algebra
-/

namespace ZilberPink.Coordinates.PairGain

open Set HodgeSum WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) (x : B.X)

theorem left_chart : (U.plus V).V.ChartQuotient U.V x x (projLeft U.r V.r) x :=
  ⟨(U.plus V).V.covers x, U.V.covers x,
    U.V.directSum_compatible_left V.V (U.weight.trans V.weight.symm) ((U.plus V).V.covers x)⟩

theorem right_chart : (U.plus V).V.ChartQuotient V.V x x (projRight U.r V.r) x :=
  ⟨(U.plus V).V.covers x, V.V.covers x,
    U.V.directSum_compatible_right V.V (U.weight.trans V.weight.symm) ((U.plus V).V.covers x)⟩

theorem lift_left {A : Mat U.r} (hA : A ∈ U.V.pointLieSpace x) :
    ∃ T : Mat V.r, block A T ∈ (U.plus V).V.pointLieSpace x := by
  obtain ⟨_,_,he,_⟩ := (left_chart U V x).projection rfl
  change ((U.plus V).V.pointLieSpace x).map _ = U.V.pointLieSpace x at he
  obtain ⟨S,hS,h⟩ := he.symm ▸ hA
  rw [U.V.directSum_lie_block V.V (U.weight.trans V.weight.symm) x hS] at hS
  rw [← h]
  exact ⟨_,hS⟩

theorem lift_right {T : Mat V.r} (hT : T ∈ V.V.pointLieSpace x) :
    ∃ A : Mat U.r, block A T ∈ (U.plus V).V.pointLieSpace x := by
  obtain ⟨_,_,he,_⟩ := (right_chart U V x).projection (U.weight.trans V.weight.symm)
  change ((U.plus V).V.pointLieSpace x).map _ = V.V.pointLieSpace x at he
  obtain ⟨S,hS,h⟩ := he.symm ▸ hT
  rw [U.V.directSum_lie_block V.V (U.weight.trans V.weight.symm) x hS] at hS
  rw [← h]
  exact ⟨_,hS⟩

theorem project_first {A : Mat U.r} {T : Mat V.r} (h : block A T ∈ (U.plus V).V.pointLieSpace x) :
    A ∈ U.V.pointLieSpace x := by
  obtain ⟨_,_,he,_⟩ := (left_chart U V x).projection rfl
  change ((U.plus V).V.pointLieSpace x).map _ = U.V.pointLieSpace x at he
  rw [← he]
  exact ⟨_,h,(projLeft _ _).l_eq (project_left _ _)⟩

theorem retain_left {Z : WeightedVariation B.M w} {P : MTQuotient V.r Z.r}
    (hp : V.V.ChartQuotient Z.V x x P x) {A : Mat U.r} {T : Mat V.r}
    (h : block A T ∈ (U.plus V).V.pointLieSpace x) :
    block A (P.l T) ∈ (U.plus Z).V.pointLieSpace x := by
  have hi : U.V.ChartQuotient U.V x x (MTQuotient.identity U.r) x :=
    ⟨U.V.covers x, U.V.covers x, MTQuotient.identity_compatible _ _ _⟩
  have hq := chartQuotient_plus hi hp
  obtain ⟨_,_,he,_⟩ := hq.projection rfl
  change ((U.plus V).V.pointLieSpace x).map _ = (U.plus Z).V.pointLieSpace x at he
  rw [← he]
  refine ⟨_,h,?_⟩
  change ((MTQuotient.identity U.r).plus P).l (block A T) = _
  rw [MTQuotient.l_plus_block,MTQuotient.l_identity]

theorem bracket_pair {A C : Mat U.r} {T S : Mat V.r} (h : block A T ∈ (U.plus V).V.pointLieSpace x)
    (h' : block C S ∈ (U.plus V).V.pointLieSpace x) :
    block (A*C-C*A) (T*S-S*T) ∈ (U.plus V).V.pointLieSpace x := by
  rw [← block_sub,← block_mul,← block_mul]
  exact ((U.plus V).V.markedGroup_rational ((U.plus V).V.covers x)).commutator_mem_lie h h'

def axisLeft : Submodule ℂ (Mat U.r) :=
  ((U.plus V).V.pointLieSpace x ⊓ (projRight U.r V.r).l.ker).map (projLeft U.r V.r).l

theorem mem_left (A : Mat U.r) : A ∈ axisLeft U V x ↔ block A 0 ∈ (U.plus V).V.pointLieSpace x := by
  constructor
  · rintro ⟨T,⟨ht,hr⟩,hl⟩
    rw [U.V.directSum_lie_block V.V (U.weight.trans V.weight.symm) x ht,hl,show (projRight U.r V.r).l T = 0 from hr] at ht
    exact ht
  intro h
  exact ⟨_,⟨h,(projRight _ _).l_eq (project_right _ _)⟩,(projLeft _ _).l_eq (project_left _ _)⟩

theorem ideal_left : Ideal (U.V.markedGroup x x) (axisLeft U V x) := by
  intro A hA C hC
  obtain ⟨T,h⟩ := lift_left U V x hA
  rw [mem_left] at hC ⊢
  simpa only [mul_zero,zero_mul,sub_self] using bracket_pair U V x h hC

theorem ideal_right : Ideal (V.V.markedGroup x x) (U.axis V x) := by
  intro T hT S hS
  obtain ⟨A,h⟩ := lift_right U V x hT
  rw [mem_axis] at hS ⊢
  simpa only [mul_zero,zero_mul,sub_self] using bracket_pair U V x h hS

end
end ZilberPink.Coordinates.PairGain
