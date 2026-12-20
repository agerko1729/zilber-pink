import ZilberPink.SpinDimensionShape
import ZilberPink.SpinDimensionModel
import ZilberPink.PermutedSpinSystem

/-! Exact orbit-rank test on a punctured line with rational ternary moving ideals. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Coordinates AffineLine PlaneVariation Matrix Module Set Filter
open scoped Topology
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {z : Space P}
    (D : V.MonodromySplit (smooth P) z)

variable {ι : Type} [Fintype ι] (K : Blocks D.moving.variation ι)
    (hK : ∀ j, ∃ J, IsAtom J ∧ Supported D J (K.part j))

include hK in
theorem exists_splitting (x : Space P) :
    ∃ F : ι → Dimension.Frame, (∀ j, (F j).Q = (K.part j).Q) ∧
      Dimension.Splits F (fun j => (K.part j).proj) D.moving.variation.label (D.moving.variation.H x x) := by
  choose J hJ hL using hK
  choose F hQ hp hl using fun j => supported_frame D (hJ j) (hL j) x
  exact ⟨F,hQ,hp,hl,K.total⟩

include hK in
theorem domain_eq_blocks : D.moving.variation.data.a (whole (Space P)) = Fintype.card ι := by
  apply Dimension.moving_domain_eq (A:=ClosedFamily.plane P) D
  intro x
  obtain ⟨F,_,hF⟩ := exists_splitting D K hK x
  exact ⟨F,_,hF⟩

include hK in
theorem domain_le_blocks : D.moving.variation.data.a (whole (Space P)) ≤ Fintype.card ι :=
  (domain_eq_blocks D K hK).le

include hK in
theorem drop_iff_of_blocks {x i : Space P} (hi : x ∈ D.moving.variation.patch i) {F : ι → Dimension.Frame}
    (hF : Dimension.Splits F (fun j => (K.part j).proj) D.moving.variation.label (D.moving.variation.H i x)) :
    D.moving.variation.pointOrbitRank x < D.moving.variation.data.a (whole (Space P)) ↔
      (∃ i, (F i).rank = 0) ∨
        ∃ i j, i ≠ j ∧ (F i).rank = 1 ∧ (F j).rank = 1 ∧ (F i).Matches (F j) := by
  apply Dimension.moving_drop_iff (A:=ClosedFamily.plane P) D _ hi hF
  intro y
  obtain ⟨G,_,hG⟩ := exists_splitting D K hK y
  exact ⟨G,_,hG⟩

theorem drop_of_ternary (h : TernaryIdeals D) (x : Space P)
    (hx : D.moving.variation.pointOrbitRank x < D.moving.variation.data.a (whole (Space P))) :
    ∃ (n : ℕ) (K : Blocks D.moving.variation (Fin n)) (F : Fin n → Dimension.Frame),
      (∀ j, ∃ J, IsAtom J ∧ Supported D J (K.part j)) ∧ (∀ j, (F j).Q = (K.part j).Q) ∧
      Dimension.Splits F (fun j => (K.part j).proj) D.moving.variation.label (D.moving.variation.H x x) ∧
      ((∃ i, (F i).rank = 0) ∨
        ∃ i j, i ≠ j ∧ (F i).rank = 1 ∧ (F j).rank = 1 ∧ (F i).Matches (F j)) := by
  obtain ⟨n,K,hK⟩ := exists_ternary_blocks D h
  obtain ⟨F,hQ,hF⟩ := exists_splitting D K hK x
  exact ⟨n,K,F,hK,hQ,hF,(drop_iff_of_blocks D K hK (D.moving.variation.covers x) hF).mp hx⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
