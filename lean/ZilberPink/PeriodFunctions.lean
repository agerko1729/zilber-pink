import ZilberPink.AnalyticFunctions

/-!
# The local coordinate rings on subsets of a period quotient
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace DomainQuotient

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
  {A : Set (DomainQuotient Γ D)} {x : A} {d k : ℕ}

def RelativeTest (x : A) (v : A → ℂ) : Prop :=
  ∃ u, Holomorphic A x.1 u ∧ u ∘ Subtype.val =ᶠ[𝓝 x] v

variable {z : DomainQuotient Γ D} (L : EmbeddingChart z k)

theorem EmbeddingChart.relative_iff (hx : x.1 ∈ L.region) (v : A → ℂ) :
    RelativeTest x v ↔ FactorsAt (B := TopCat.of A) (L.coord ∘ Subtype.val) x v := by
  constructor
  · rintro ⟨u,hu,he⟩
    obtain ⟨g,hg,hh⟩ := L.factors _ hx _ _ hu
    refine ⟨g,hg,?_⟩
    filter_upwards [(continuous_subtype_val.tendsto x).eventually hh,he] with y hy ht
    exact (hy y.property).trans ht
  rintro ⟨g,hg,he⟩
  exact ⟨g ∘ L.coord,((L.holomorphic _ hx).mono (subset_univ _)).comp x.2 hg,he⟩

def functions (A : Set (DomainQuotient Γ D))
    (h : ∀ y : A, ∃ k, Nonempty (EmbeddingChart y.1 k)) : AnalyticFunctions (TopCat.of A) where
  test := RelativeTest
  chart x := by
    obtain ⟨k,⟨L⟩⟩ := h x
    refine ⟨k,L.coord ∘ Subtype.val,(L.continuous _ L.mem).comp continuous_subtype_val.continuousAt,?_⟩
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (L.isOpen.mem_nhds L.mem)] with y hy
    exact L.relative_iff hy

variable (hp : Continuous (project (Γ := Γ) (D := D)))
include hp

theorem relative_iff (u : DomainQuotient Γ D → ℂ) :
    RelativeTest x (u ∘ Subtype.val) ↔ Holomorphic A x.1 u := by
  refine ⟨?_,fun hu => ⟨u,hu,EventuallyEq.rfl⟩⟩
  rintro ⟨g,⟨C,hC,f,hf,hg⟩,he⟩
  refine ⟨C,hC,f,hf,?_⟩
  have hw := (eventually_nhds_subtype_iff A x (fun y => g y = u y)).mp he
  have ht : Tendsto (project (Γ := Γ) (D := D)) (𝓝 C) (𝓝 x.1) := hC ▸ hp.tendsto C
  filter_upwards [hg,ht.eventually (eventually_nhdsWithin_iff.mp hw)] with y hy hu ha
  exact (hy ha).trans (hu ha)

end DomainQuotient
end
end ZilberPink.Coordinates
