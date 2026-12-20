import ZilberPink.PairGainIndependent

/-!
# Perfection of the part of a kernel in the derived algebra

Commutators of members of the ideal span the ideal whenever
the ideal lies in the derived span. The Weil metric supplies
the invariant complement used for the projection.
-/

namespace ZilberPink.Coordinates.PairGain

open Set
open scoped ComplexOrder
noncomputable section
variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G) {H : Mat r} (hp : H.PosDef)
    (ht : ∀ A ∈ lie G, ∃ T ∈ lie G, A.conjTranspose * H = H * T)

include hG hp ht in
theorem ideal_le_of_brackets {J K : Submodule ℂ (Mat r)} (hj : Ideal G J) (hd : J ≤ derivedSpan G)
    (hk : ∀ A ∈ J, ∀ B ∈ J, A * B - B * A ∈ K) : J ≤ K := by
  have hle := hd.trans hG.derivedSpan_le
  obtain ⟨U,hU,hdis,hu⟩ := complement hp ht hj
  have hh : derivedSpan G ≤ (J ⊓ K) ⊔ U := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨X,hX,Y,_,rfl⟩
    obtain ⟨A,hA,B,hB,h₁⟩ := hu X
    obtain ⟨C,hC,D,hD,h₂⟩ := hu Y
    refine Submodule.mem_sup.mpr ⟨_,⟨hj _ (hle hA) _ hC,hk _ hA _ hC⟩,_,
      U.sub_mem (hU _ hX _ hD) (hU _ (hle hC) _ hB),?_⟩
    rw [← h₁,← h₂]
    simp only [mul_add,add_mul]
    abel
  intro T hT
  obtain ⟨A,hA,B,hB,he⟩ := Submodule.mem_sup.mp (hh (hd hT))
  have hb : B ∈ J := (eq_sub_iff_add_eq'.mpr he) ▸ J.sub_mem hT hA.1
  rw [← he,Submodule.disjoint_def.mp hdis B hb hB,add_zero]
  exact hA.2

variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) (x : B.X)

theorem ideal_restriction : Ideal (U.V.markedGroup x x) (restriction U V x) :=
  fun A hA C hC => ⟨bracket_mem_derivedSpan hA ((U.V.markedGroup_rational (U.V.covers x)).derivedSpan_le hC.1),
    ideal_left U V x A hA C hC.2⟩

theorem restriction_le_of_brackets {K : Submodule ℂ (Mat U.r)}
    (hk : ∀ A ∈ restriction U V x, ∀ C ∈ restriction U V x, A * C - C * A ∈ K) :
    restriction U V x ≤ K := by
  have hb := U.V.polarized x x (U.V.covers x)
  exact ideal_le_of_brackets (U.V.markedGroup_rational (U.V.covers x)) (weil_posDef hb)
    (fun _ h => point_adjoint hb h) (ideal_restriction U V x) inf_le_left hk

end
end ZilberPink.Coordinates.PairGain
