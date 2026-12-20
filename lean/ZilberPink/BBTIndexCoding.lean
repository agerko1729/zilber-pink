import ZilberPink.BBTIndexTuple
import ZilberPink.BBTSquareRestriction

/-!
# The reduced algebraic target of a closed affine period embedding
-/

namespace ZilberPink.Coordinates.Variation
open Set Filter Function DomainQuotient Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ)

structure AffinePeriodEmbedding (d : ℕ) where
  coord : DomainQuotient Γ (V.hodgeDomain z) → Vec d
  closed : IsClosedEmbedding coord
  algebraic : ∃ G : Set (PrimeChart.Pol d), ∀ y, y ∈ range coord ↔ ∀ p ∈ G, MvPolynomial.eval y p = 0
  regular : M.RegularInCharts (PeriodAffine.model d) (PeriodAffine.into ∘ coord ∘ V.hodgePeriodMap hg hs ∘ M.point)
  analytic : ∀ b i, Holomorphic univ b (fun u => coord u i)
  recovers : ∀ b, ∃ (k : ℕ) (L : EmbeddingChart b k) (g : Vec d → Vec k),
    AnalyticAt ℂ g (coord b) ∧ ∀ᶠ u in 𝓝 b, L.coord u = g (coord u)

namespace AffinePeriodEmbedding
variable {V hs hg} {d : ℕ} (A : V.AffinePeriodEmbedding hs hg d)
local notation "N" => PeriodAffine.model d

abbrev Y := A.regular.imageClosure (whole X)

abbrev target := (PeriodAffine.model d).onSubvariety A.Y

def f (x : X) : (A.Y : Set (PeriodAffine.Space d)) :=
  ⟨PeriodAffine.into (A.coord (V.hodgePeriodMap hg hs (M.point x))),subset_closure ⟨x,mem_univ _,rfl⟩⟩

theorem dense : DenseRange A.f := by
  intro t
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_mono _ t.property
  rintro _ ⟨x,_,rfl⟩
  exact ⟨A.f x,⟨x,rfl⟩,rfl⟩

private theorem same : A.target.SameCoordinates N Subtype.val :=
  fun y => ⟨1,one_ne_zero,(one_smul ℂ ((PeriodAffine.model d).rep y.val)).symm⟩

def read : A.target.Points → Vec d := PeriodAffine.coords ∘ A.same.regular.onPoints

theorem closed_read : IsClosedEmbedding A.read := by
  apply PeriodAffine.coords.isClosedEmbedding.comp
  refine ⟨A.same.isEmbedding_points,?_⟩
  have hh : range A.same.regular.onPoints = (PeriodAffine.model d).value ⁻¹' (A.Y : Set _) := by
    ext t
    exact ⟨fun ⟨y,he⟩ => he ▸ (A.target.value y).property,
      fun hy => ⟨A.target.point ⟨(PeriodAffine.model d).value t,hy⟩,rfl⟩⟩
  rw [hh]
  exact A.Y.isClosed.preimage (PeriodAffine.model d).continuous_value

theorem read_mem (t : A.target.Points) : A.read t ∈ range A.coord := by
  obtain ⟨G,hG⟩ := A.algebraic
  have h : (A.Y : Set _) ⊆ (PeriodAffine.coords ∘ (PeriodAffine.model d).point) ⁻¹' range A.coord := by
    apply closure_minimal _ (PeriodAffine.isClosed_preimage hG)
    rintro _ ⟨x,_,rfl⟩
    exact ⟨V.hodgePeriodMap hg hs (M.point x),(PeriodAffine.coords_into _).symm⟩
  exact h (A.target.value t).property

def encode (t : A.target.Points) : DomainQuotient Γ (V.hodgeDomain z) := (A.read_mem t).choose

theorem coord_encode (t : A.target.Points) : A.coord (A.encode t) = A.read t := (A.read_mem t).choose_spec

theorem closed_encode : IsClosedEmbedding A.encode := by
  apply A.closed.of_comp_iff.mp
  rw [show A.coord ∘ A.encode = A.read from funext A.coord_encode]
  exact A.closed_read

theorem encode_f (x : X) : A.encode (A.target.point (A.f x)) = V.hodgePeriodMap hg hs (M.point x) := by
  apply A.closed.injective
  rw [A.coord_encode]
  exact PeriodAffine.coords_into _

theorem chart_encode (t : A.target.Points) :
    A.target.chart 0 (A.target.value t) = Fin.cons 1 (A.coord (A.encode t)) := by
  rw [A.coord_encode]
  exact PeriodAffine.target_chart (A.same.regular.onPoints t)

end AffinePeriodEmbedding
end
end ZilberPink.Coordinates.Variation
