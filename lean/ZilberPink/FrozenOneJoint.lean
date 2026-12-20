import ZilberPink.FrozenOnePerfect

/-!
# The shared ideal for a pair of factors

Two lifted axes can act on different blocks of the
complementary summand. There their commutator vanishes.
On the first summand their commutators span the entire
common ideal in the derived algebra.
-/

namespace ZilberPink.Coordinates.PairGain

open Set HodgeSum WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V Z : WeightedVariation B.M w) (x : B.X)

theorem project_second {A : Mat U.r} {T : Mat V.r} (h : block A T ∈ (U.plus V).V.pointLieSpace x) :
    T ∈ V.V.pointLieSpace x := by
  obtain ⟨_,_,he,_⟩ := (right_chart U V x).projection (U.weight.trans V.weight.symm)
  change ((U.plus V).V.pointLieSpace x).map _ = V.V.pointLieSpace x at he
  rw [← he]
  exact ⟨_,h,(projRight _ _).l_eq (project_right _ _)⟩

theorem lift_retain {P : MTQuotient V.r Z.r} (hp : V.V.ChartQuotient Z.V x x P x)
    {A : Mat U.r} {T : Mat Z.r} (h : block A T ∈ (U.plus Z).V.pointLieSpace x) :
    ∃ S : Mat V.r, block A S ∈ (U.plus V).V.pointLieSpace x ∧ P.l S = T := by
  have hi : U.V.ChartQuotient U.V x x (MTQuotient.identity U.r) x :=
    ⟨U.V.covers x, U.V.covers x, MTQuotient.identity_compatible _ _ _⟩
  obtain ⟨_,_,he,_⟩ := (chartQuotient_plus hi hp).projection rfl
  change ((U.plus V).V.pointLieSpace x).map _ = (U.plus Z).V.pointLieSpace x at he
  obtain ⟨K,hK,eq⟩ := he.symm ▸ h
  let C := (projLeft U.r V.r).l K
  let S := (projRight U.r V.r).l K
  have hk : K = block C S := U.V.directSum_lie_block V.V (U.weight.trans V.weight.symm) x hK
  have e : block C (P.l S) = block A T := by
    have ee : ((MTQuotient.identity U.r).plus P).l (block C S) = block A T := hk ▸ eq
    rwa [MTQuotient.l_plus_block,MTQuotient.l_identity] at ee
  have ec : C = A := by simpa only [firstMat_block] using congrArg firstMat e
  have et : P.l S = T := by simpa only [secondMat_block] using congrArg secondMat e
  exact ⟨S,ec ▸ (hk ▸ hK),et⟩

theorem axisLeft_le {P : MTQuotient V.r Z.r} (hp : V.V.ChartQuotient Z.V x x P x) :
    axisLeft U V x ≤ axisLeft U Z x := by
  intro A hA
  rw [mem_left] at hA ⊢
  have h := retain_left U V x hp hA
  rwa [map_zero] at h

private theorem bracket_common {A C : Mat U.r} (hA : A ∈ axisLeft U V x) (hC : C ∈ axisLeft U Z x) :
    A*C-C*A ∈ axisLeft U (V.plus Z) x := by
  obtain ⟨R,hR,hr⟩ := lift_retain U (V.plus Z) V x (left_chart V Z x) ((mem_left U V x A).mp hA)
  obtain ⟨S,hS,hs⟩ := lift_retain U (V.plus Z) Z x (right_chart V Z x) ((mem_left U Z x C).mp hC)
  have he := V.V.directSum_lie_block Z.V (V.weight.trans Z.weight.symm) x (project_second U _ x hR)
  have hf := V.V.directSum_lie_block Z.V (V.weight.trans Z.weight.symm) x (project_second U _ x hS)
  have hu : R = block 0 ((projRight V.r Z.r).l R) := he.trans (congrArg (fun K => block K _) hr)
  have hv : S = block ((projLeft V.r Z.r).l S) 0 := hf.trans (congrArg (fun K => block _ K) hs)
  have h : R*S-S*R = 0 := by
    let D := (projRight V.r Z.r).l R
    let E := (projLeft V.r Z.r).l S
    have hk : block 0 D * block E 0 - block E 0 * block 0 D = 0 := by
      simp only [block_mul,mul_zero,zero_mul,sub_self]
    exact (congrArg₂ (fun R S => R*S-S*R) hu hv).trans hk
  exact (mem_left U (V.plus Z) x _).mpr (h ▸ bracket_pair U (V.plus Z) x hR hS)

theorem restriction_plus : restriction U (V.plus Z) x = restriction U V x ⊓ restriction U Z x := by
  apply le_antisymm
  · exact le_inf (inf_le_inf le_rfl (axisLeft_le U (V.plus Z) V x (left_chart V Z x)))
      (inf_le_inf le_rfl (axisLeft_le U (V.plus Z) Z x (right_chart V Z x)))
  let J := restriction U V x ⊓ restriction U Z x
  have hj : Ideal (U.V.markedGroup x x) J := fun _ hA _ hC =>
    ⟨ideal_restriction U V x _ hA _ hC.1,ideal_restriction U Z x _ hA _ hC.2⟩
  have hd : J ≤ derivedSpan (U.V.markedGroup x x) := fun _ h => h.1.1
  have hb := U.V.polarized x x (U.V.covers x)
  refine le_inf hd (ideal_le_of_brackets (U.V.markedGroup_rational (U.V.covers x)) (weil_posDef hb)
    (fun _ h => point_adjoint hb h) hj hd ?_)
  exact fun _ hA _ hC => bracket_common U V Z x hA.1.2 hC.2.2

end
end ZilberPink.Coordinates.PairGain
