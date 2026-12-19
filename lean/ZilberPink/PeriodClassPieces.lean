import ZilberPink.PeriodClassModel

/-!
# A single algebraic code for periods, generically regular on every subvariety
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

open AffineTest
variable {z : A.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)

structure PeriodCode where
  d : ℕ
  code : A.X → Ambient.Space d
  equal : ∀ x y, code x = code y ↔ V.chosenPeriodMap hg x = V.chosenPeriodMap hg y
  pieces : ∀ Y : Subvariety A.X, ∃ P : SmoothPiece A Y,
    P.B.M.RegularInCharts (Ambient.model d) (code ∘ P.val)

theorem exists_periodCode (hl : V.DomainLevel A.smooth z Γ) : Nonempty (V.PeriodCode hg) := by
  obtain ⟨T,b,F,hT,hb,he,hh⟩ := A.M.sample_classes (V.chosenPeriodMap hg) (V.isClosed_period_relation A.smooth hg hl)
  refine ⟨⟨_,fun x => code b (F x),fun x y => (code_eq_iff (hb x)).trans (hh x y),?_⟩⟩
  intro Y
  let U := A.M.goodCoordinates Y (Order.height Y).toNat
  have ho : IsOpen U := A.M.isOpen_goodCoordinates _ _
  letI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open ho (A.M.exists_goodCoordinates Y))
  let B : ModelObj := ⟨_,A.n,A.M.onOpenClosed ho Y.isClosed,
    (A.M.smooth_on_goodCoordinates ho inter_subset_left).smooth⟩
  let P : SmoothPiece A Y := ⟨B,Subtype.val,(A.M.sameCoordinates_onOpenClosed ho Y.isClosed).regular,
    Topology.IsEmbedding.subtypeVal,U,ho,Subtype.range_val⟩
  obtain ⟨W,hw,hW,_,hf⟩ := regular_code (M := B.M) hT (F ∘ P.val)
    (fun x => hb (P.val x)) (fun j x h => he j (P.val x) h) isOpen_univ univ_nonempty
  letI := B.irreducible_openPart hw hW
  let Q : SmoothPiece B (whole B.X) := ⟨B.openPart hw,Subtype.val,(B.M.sameCoordinates_restrictOpen hw).regular,
    Topology.IsEmbedding.subtypeVal,W,hw,Subtype.range_val.trans (inter_univ W).symm⟩
  exact ⟨P.refineOpen Q,hf⟩

end Variation
end
end ZilberPink.Coordinates
