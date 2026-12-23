import ZilberPink.TestEquivalenceClasses
import ZilberPink.PeriodRationalRegular
import ZilberPink.PeriodClassDimension
import ZilberPink.SubperiodRelation
import ZilberPink.PeriodRationalImageOpen
import ZilberPink.MultisectionExtension
import ZilberPink.GOTransport

/-!
# A generically regular projective model classifying periods in all dimensions
-/

/-!
## Generically regular coordinates for an arbitrary closed equivalence relation
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffineTest
namespace ProjectiveModel

variable {X A : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n) (f : X → A)

theorem generic_quotient [IrreducibleSpace X] (h : IsClosed {t : M.Product M | f t.fst = f t.snd}) :
    ∃ (d : ℕ) (g : X → Ambient.Space d), (∀ x y, g x = g y ↔ f x = f y) ∧
      ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ (W : Set X) (hw : IsOpen W), W.Nonempty ∧ W ⊆ U ∧
          (M.restrictOpen hw).RegularInCharts (Ambient.model d) (fun x => g x.val) := by
  obtain ⟨Q,B,F,hQ,hb,he,hh⟩ := M.sample_classes f h
  refine ⟨_,fun x => code B (F x),fun x y => (code_eq_iff (hb x)).trans (hh x y),?_⟩
  exact fun _ ho hn => regular_code hQ F hb he ho hn

end ProjectiveModel
end
end ZilberPink.Coordinates

/-! ## Dimension and image of the period model -/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

variable {z : A.X} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)

/-- The code separates classes on the entire base. Only its
restriction to the given nonempty open is required to be regular. -/
structure GenericPeriodModel where
  d : ℕ
  code : A.X → Ambient.Space d
  equal : ∀ x y, code x = code y ↔ V.chosenPeriodMap hg x = V.chosenPeriodMap hg y
  U : Set A.X
  openU : IsOpen U
  nonempty : U.Nonempty
  regular : (A.M.restrictOpen openU).RegularInCharts (Ambient.model d) (code ∘ Subtype.val)

theorem exists_genericPeriodModel (hl : V.DomainLevel A.smooth z Γ)
    {W : Set A.X} (ho : IsOpen W) (hn : W.Nonempty) :
    ∃ D : V.GenericPeriodModel hg, D.U ⊆ W := by
  obtain ⟨d,g,he,h⟩ := A.M.generic_quotient (V.chosenPeriodMap hg) (V.isClosed_period_relation A.smooth hg hl)
  obtain ⟨U,hu,hU,hW,hr⟩ := h W ho hn
  exact ⟨⟨d,g,he,U,hu,hU,hr⟩,hW⟩

namespace GenericPeriodModel
variable {V hg} (D : V.GenericPeriodModel hg) (hl : V.DomainLevel A.smooth z Γ)

instance : IrreducibleSpace D.U := A.irreducible_openPart D.openU D.nonempty

abbrev incl := (A.M.sameCoordinates_restrictOpen D.openU).regular

def target := D.regular.imageClosure (whole D.U)

include hl in
theorem dimension (Y : Subvariety D.U) :
    sdim (D.regular.imageClosure Y) = V.data.p (D.incl.imageClosure Y) :=
  (V.period_dimension_of_classes A.smooth hg hl (A := A.openPart D.openU) D.incl D.regular Y
    (fun a _ b _ => D.equal a.val b.val)).symm

include hl in
theorem target_dim : sdim D.target = V.data.p (whole A.X) := by
  rw [target,D.dimension hl,D.incl.imageClosure_whole]
  simpa only [DenseRange,Subtype.range_val] using D.openU.dense D.nonempty

theorem contains_open : ∃ O : Set (Ambient.Space D.d), IsOpen O ∧
    ((D.target : Set _) ∩ O).Nonempty ∧ (D.target : Set _) ∩ O ⊆ D.code '' D.U := by
  obtain ⟨O,ho,hn,hi⟩ := D.regular.exists_open_in_image (whole D.U)
  refine ⟨O,ho,hn,fun _ hx => ?_⟩
  obtain ⟨x,_,rfl⟩ := hi hx
  exact ⟨x.1,x.2,rfl⟩

end GenericPeriodModel

end Variation
end
end ZilberPink.Coordinates
