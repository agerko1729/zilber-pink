import ZilberPink.AffinePrincipalProjection
import ZilberPink.AAGRestriction

/-!
# Restricting a normalizing projection to a smaller affine complement
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.CoverProjection

open MvPolynomial
variable {A : ModelObj} {d : ℕ} (G : A.M.CoverProjection d)

namespace Refinement

variable (q : PrimeChart.Pol d)

def equation := bind₁ G.equations q

def locus : Set A.X :=
  G.U ∩ {x | A.M.rep x G.j ≠ 0 → MvPolynomial.eval (A.M.chart G.j x) (equation G q) = 0}ᶜ

theorem open_locus : IsOpen (locus G q) :=
  G.openU.inter (A.M.isClosed_chart_equation G.j _).isOpen_compl

theorem mem_locus (x : G.region) :
    A.M.value x.val ∈ locus G q ↔ (G.proj x).val ∈ AffinePrincipal.region q := by
  have he : MvPolynomial.eval (A.M.chart G.j (A.M.value x.val)) (equation G q) =
      MvPolynomial.eval (G.proj x).val q := by
    rw [funext (G.eval_proj x)]
    exact MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) _ _ _
  change (_ ∧ ¬ (_ → _)) ↔ MvPolynomial.eval (G.proj x).val q ≠ 0
  rw [he]
  exact ⟨fun h hz => h.2 (fun _ => hz),fun h => ⟨x.property,fun ht => h (ht (G.coord_ne _ x.property))⟩⟩

abbrev source := A.M.value ⁻¹' locus G q
def incl : C(source G q,G.region) :=
  ⟨fun x => ⟨x.val,x.property.1⟩,continuous_subtype_val.subtype_mk _⟩

def project (x : source G q) : AffinePrincipal.region q :=
  ⟨(G.proj (incl G q x)).val,(mem_locus G q _).mp x.property⟩

variable {q} (h : G.p ∣ q)

def target : C(AffinePrincipal.region q,AffinePrincipal.region G.p) := by
  have ht : AffinePrincipal.region q ⊆ AffinePrincipal.region G.p := by
    intro t ht he
    exact ht (zero_dvd_iff.mp (he ▸ map_dvd (MvPolynomial.eval t) h))
  exact ⟨fun t => ⟨t.val,ht t.property⟩,continuous_subtype_val.subtype_mk _⟩

theorem commutes (x : source G q) : G.proj (incl G q x) = target G h (project G q x) := rfl

include h in
theorem cover : IsCoveringMap (project G q) := by
  refine PathCover.covering_restriction G.cover (j := incl G q) (i := target G h)
    (Topology.IsEmbedding.of_comp (incl G q).continuous continuous_subtype_val Topology.IsEmbedding.subtypeVal)
    (Topology.IsEmbedding.of_comp (target G h).continuous continuous_subtype_val Topology.IsEmbedding.subtypeVal)
    (commutes G h) ?_
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨project G q z,rfl⟩
  rintro ⟨z,hz⟩
  exact ⟨⟨x.val,(mem_locus G q x).mpr (hz ▸ z.property)⟩,rfl⟩

end Refinement

end ProjectiveModel.CoverProjection
end
end ZilberPink.Coordinates
