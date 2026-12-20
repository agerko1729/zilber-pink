import ZilberPink.DomainQuotient
import ZilberPink.FlagStabilizer

/-! Passing between nested levels on the same polarized domain. -/

namespace ZilberPink.Coordinates.DomainQuotient

open Set Filter Function PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ H : Subgroup (RationalChange r)} (h : Γ ≤ H) (D : Set (polarizedFrames w a Q))

/-- Every representative of a class from the domain belongs to the domain. -/
def Saturated (H : Subgroup (RationalChange r)) (D : Set (polarizedFrames w a Q)) : Prop :=
  ∀ B ∈ D, ∀ C, mk H C = mk H B → C ∈ D

theorem saturated_univ : Saturated H (univ : Set (polarizedFrames w a Q)) :=
  fun _ _ _ _ => mem_univ _

include h in
theorem mk_eq_of_le {B C : polarizedFrames w a Q} (he : mk Γ B = mk Γ C) : mk H B = mk H C := by
  obtain ⟨e,he,ht⟩ := (mk_eq_iff Γ _ _).mp he
  exact (mk_eq_iff H _ _).mpr ⟨e,h he,ht⟩

theorem Saturated.local_of_le (hD : Saturated H D) (h : Γ ≤ H) : LocallySaturated Γ D :=
  fun _ _ => .of_forall fun C ⟨B,hB,he⟩ => hD B hB C (mk_eq_of_le h he.symm)

private def ambientReduce : PolarizedQuotient w a Q Γ → PolarizedQuotient w a Q H :=
  Quotient.lift (mk H) (fun _ _ he => mk_eq_of_le h (Quotient.sound he))

def reduce (x : DomainQuotient Γ D) : DomainQuotient H D :=
  ⟨ambientReduce h x.val, by
    obtain ⟨B,hB,he⟩ := x.property
    exact ⟨B,hB,congrArg (ambientReduce h) he⟩⟩

@[simp] theorem reduce_project (B : D) : reduce h D (project B) = project B := rfl

theorem surjective_reduce : Surjective (reduce h D) := by
  rintro y
  obtain ⟨B,rfl⟩ := surjective_project y
  exact ⟨project B,rfl⟩

theorem continuous_reduce : Continuous (reduce h D) := by
  have ht : Topology.IsQuotientMap (mk (w:=w) (a:=a) (Q:=Q) Γ) := isQuotientMap_quotient_mk'
  have hh : Continuous (ambientReduce (w:=w) (a:=a) (Q:=Q) h) :=
    ht.continuous_iff.mpr isQuotientMap_quotient_mk'.continuous
  exact (hh.comp continuous_subtype_val).subtype_mk _

variable (hQ : ∀ e ∈ H, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)

include hQ in
theorem isOpenMap_reduce_of_local (hD : LocallySaturated H D) : IsOpenMap (reduce h D) := by
  intro U hU
  have ht : Continuous (project (Γ:=Γ) (D:=D)) :=
    (isQuotientMap_quotient_mk'.continuous.comp continuous_subtype_val).subtype_mk _
  have he : reduce h D '' U = project (Γ:=H) '' (project (Γ:=Γ) ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨B,rfl⟩ := surjective_project x
      exact ⟨B,hx,rfl⟩
    rintro ⟨B,hB,rfl⟩
    exact ⟨project B,hB,rfl⟩
  rw [he]
  exact (DomainQuotient.isOpenQuotientMap hQ hD).isOpenMap _ (hU.preimage ht)

include hQ in
theorem isOpenMap_reduce (hD : Saturated H D) : IsOpenMap (reduce h D) :=
  isOpenMap_reduce_of_local h D hQ (hD.local_of_le D le_rfl)

end
end ZilberPink.Coordinates.DomainQuotient
