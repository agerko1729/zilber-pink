import ZilberPink.SpinEllipticFrame
import ZilberPink.SpinDimensionBlocks
import ZilberPink.EllipticFactorSum

/-! A finite sum of elliptic structures representing a split family of isotropic ternary structures. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Set Function WeightedVariation
noncomputable section


open Legendre.Factors (Decomposition)
variable {ι : Type} {F : ι → Frame} (D : ∀ i, EllipticLift (F i))

abbrev ellipticSum (L : List ι) : WeightedVariation base.M 1 :=
  sum (L.map fun i => (D i).elliptic)

theorem ellipticSum_representation (L : List ι) :
    (ellipticSum D L).V.LocalHodgeRepresentation (joint F L).V := by
  induction L with
  | nil => exact representation_empty _ _
  | cons i L ih => exact representation_plus (D i).representation ih

theorem ellipticSum_decomposition (L : List ι) :
    ∃ u : Fin L.length → ℂ,
      Nonempty (Decomposition (ellipticSum D L).V.label ((ellipticSum D L).V.H Joint.mark Joint.mark) u) := by
  induction L with
  | nil => exact ⟨Fin.elim0,⟨Decomposition.empty (I:=Fin 0) _⟩⟩
  | cons i L ih =>
    obtain ⟨u,⟨P⟩⟩ := ih
    let A := Decomposition.single (I:=Unit) (D i).pos
    let f : Fin (L.length+1) → Unit ⊕ Fin L.length := Fin.cases (Sum.inl ()) Sum.inr
    have hf : Surjective f := by
      rintro (_ | j)
      · exact ⟨0,rfl⟩
      exact ⟨j.succ,rfl⟩
    exact ⟨_,⟨(A.plus P).reindex f hf (fun _ => rfl)⟩⟩

variable [Fintype ι] {r : ℕ} {P : ι → MTQuotient r 3} {a : Fin r → ℤ} {Q : Square r ℚ} {B : Mat r}

theorem Splits.exists_elliptic (h : Splits F P a B) (hB : Polarized 0 a Q B) (hi : ∀ i, Isotropic (F i).Q) :
    ∃ (E : WeightedVariation base.M 1) (u : Fin (Fintype.card ι) → ℂ),
      Nonempty (Decomposition E.V.label (E.V.H Joint.mark Joint.mark) u) ∧
        E.V.LocalHodgeRepresentation (system hB).V := by
  let D := fun i => Classical.choice ((F i).ellipticLift (hi i))
  let L := (Finset.univ : Finset ι).toList
  have he : L.length = Fintype.card ι := by rw [show L = Finset.univ.toList from rfl,Finset.length_toList,Finset.card_univ]
  rw [← he]
  obtain ⟨u,hu⟩ := ellipticSum_decomposition D L
  exact ⟨_,u,hu,(ellipticSum_representation D L).trans (h.quotient hB).representation⟩

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
