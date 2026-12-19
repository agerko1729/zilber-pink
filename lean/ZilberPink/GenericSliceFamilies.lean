import ZilberPink.AAWFamily
import ZilberPink.ArithmeticDensity

/-!
# A countable collection of coefficient spaces for all closed subsets
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace GenericSlice

open ProjectiveModel
variable {A B : ModelObj}

abbrev Param (k : {n : ℕ // 0 < n}) := Ambient.obj k.val k.property

abbrev Tests (A : ModelObj) (k : {n : ℕ // 0 < n}) :=
  {S : Set ((Param k).M.Product A.ambient.M) //
    Chow.DefinedOverAlgebraics ((Param k).M.segre A.ambient.M).chow S}

instance (k : {n : ℕ // 0 < n}) : Countable (Tests A k) := by
  let M := (Param k).M.segre A.ambient.M
  have hc : {S : Set ((Param k).M.Product A.ambient.M) | Chow.DefinedOverAlgebraics M.chow S}.Countable :=
    (Chow.described_countable M.chow).mono fun _ h =>
      Chow.described_of_definedOverAlgebraics (M.coordinates_pos (Classical.arbitrary _)) h
  exact hc.to_subtype

abbrev Families (A : ModelObj) := Σ k, Tests A k

def fiber (F : Families A) (y : (Param F.1).X) : Set A.X :=
  {x | Product.mk y (A.intoAmbient x) ∈ F.2.val}

/-- Countably many types of equations suffice. Their coefficients
run over entire complex parameter spaces. -/
theorem exists_family {T : Set A.X} (hT : IsClosed T) :
    ∃ F : Families A, ∃ y, fiber F y = T := by
  obtain ⟨D,R,y,he,_,ha⟩ := A.ambient.exists_projective_coefficient_family A.ambient_stable
    (isClosed_closure : IsClosed (closure (A.intoAmbient '' T)))
  let F : Families A := ⟨⟨D.n,D.positive_ambient⟩,⟨_,ha⟩⟩
  refine ⟨F,y,?_⟩
  change A.intoAmbient ⁻¹' R y = T
  rw [he,← A.isEmbedding_intoAmbient.isInducing.closure_eq_preimage_closure_image,hT.closure_eq]

abbrev probe (F : Families A) := A.product (Param F.1)

theorem closed_incidence (F : Families A) :
    IsClosed {v : A.M.Product (probe F).M | v.fst ∈ fiber F v.snd.snd} := by
  let P := Param F.1
  let M := P.M.segre A.ambient.M
  have hc : IsClosed F.2.val := M.isClosed_of_described (Chow.described_of_definedOverAlgebraics
    (M.coordinates_pos (Classical.arbitrary _)) F.2.property)
  have hu := (A.M.regular_snd P.M).comp (A.M.regular_snd (probe F).M)
  have hv := A.regular_intoAmbient.comp (A.M.regular_fst (probe F).M)
  exact hc.preimage (hu.segreMk hv).continuous

end GenericSlice
end
end ZilberPink.Coordinates
