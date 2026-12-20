import ZilberPink.SpreadRange
import ZilberPink.ArithmeticDensity
import ZilberPink.AffinePowerIso

/-!
# Countably many coordinate presentations of arithmetic bases
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ArithmeticBase

abbrev Closed (n : ℕ) := ↥(Chow.described (Ambient.model n).chow)
abbrev Code := (n : ℕ) × Closed n × Closed n

theorem countable : Countable Code := by
  haveI (n : ℕ) : Countable (Closed n) := (Chow.described_countable _).to_subtype
  unfold Code
  infer_instance

def locus (C : Code) : Set (Ambient.Space C.1) := C.2.1.val \ C.2.2.val

/-- A regular embedding with the given range. The last field detects
regularity of maps into the source by composition with the embedding. -/
structure Presentation (C : Code) (B : ModelObj) where
  f : B.X → Ambient.Space C.1
  regular : B.M.RegularInCharts (Ambient.model C.1) f
  injective : Injective f
  image : range f = locus C
  detects : ∀ (A : ModelObj) (g : A.X → B.X), A.M.RegularInCharts (Ambient.model C.1) (f ∘ g) →
    A.M.RegularInCharts B.M g

theorem exists_code (B : ModelObj) (h : B.M.StableOverAlgebraics) :
    ∃ C, Nonempty (Presentation C B) := by
  let R := range B.intoAmbient
  let G := B.ambient_stable
  have hr (σ : ArithmeticAut) : MapsTo (G.act σ) R R := by
    rintro _ ⟨x,rfl⟩
    exact ⟨h.act σ x,B.intoAmbient_coordinates.act_eq h G σ x⟩
  have hc (σ : ArithmeticAut) : MapsTo (G.act σ) (closure R) (closure R) :=
    (hr σ).closure (G.act σ).continuous
  have hd (σ : ArithmeticAut) : MapsTo (G.act σ) (closure R \ R) (closure R \ R) :=
    fun _ hx => ⟨hc σ hx.1,G.mapsTo_compl hr σ hx.2⟩
  have ho : IsClosed (closure R \ R) :=
    isOpen_compl_iff.mp B.isLocallyClosed_range_intoAmbient.isOpen_coborder
  let C : Code := ⟨B.n,⟨_,Chow.described_of_definedOverAlgebraics B.positive_ambient
      (G.defined_of_mapsTo isClosed_closure hc)⟩,
    ⟨_,Chow.described_of_definedOverAlgebraics B.positive_ambient (G.defined_of_mapsTo ho hd)⟩⟩
  refine ⟨C,⟨⟨B.intoAmbient,B.regular_intoAmbient,B.isEmbedding_intoAmbient.injective,?_,
    fun _ _ hg => B.intoAmbient_coordinates.regular_of_comp hg⟩⟩⟩
  change R = closure R \ (closure R \ R)
  ext x
  exact ⟨fun hx => ⟨subset_closure hx,fun hn => hn.2 hx⟩,fun hx => Classical.byContradiction fun hn => hx.2 ⟨hx.1,hn⟩⟩

end ArithmeticBase
end
end ZilberPink.Coordinates
