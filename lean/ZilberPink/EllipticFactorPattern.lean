import ZilberPink.EllipticFactorClasses
import ZilberPink.CorrespondencePointClassification

/-!
# Simultaneous fixed coordinates and correspondence curves
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine PeriodSquare
noncomputable section

variable {I X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (f : I → X → Space twice)

def values (x : X) (i : I) := coord (f i x)

def edge (i j : I) (x : X) : Plane := ⟨f i x,f j x⟩

/-- Quadratic coordinates are fixed and each matched pair lies on a rational correspondence. -/
structure Pattern (f : I → X → Space twice) (Y : Subvariety X) (u : I → ℂ) : Prop where
  fixed : ∀ i, u i ∈ exceptional → ∀ x ∈ (Y : Set X), values f x i = u i
  curve : ∀ i j, PeriodMatch (u i) (u j) →
    ∃ G : Graph, G.Rational ∧ ∀ x ∈ (Y : Set X), edge f i j x ∈ G.hull

variable [Finite I] {f}

theorem Pattern.classes_le {Y : Subvariety X} {u : I → ℂ} (h : Pattern f Y u) {x : X}
    (hx : x ∈ (Y : Set X)) : (parameterClasses (values f x)).ncard ≤ (parameterClasses u).ncard := by
  apply parameterClasses_mono
  · exact fun i hi hj => hi ((h.fixed i hj x hx).symm ▸ hj)
  intro i j hi hj he
  obtain ⟨G,hr,hg⟩ := h.curve i j he
  have hs : SpecialCurve G.variety := Or.inr (Or.inr ⟨G,hr,rfl⟩)
  have hu := (PeriodSquare.pair.domain_isGreatest G.variety).2 ⟨edge f i j x,hg x hx,rfl⟩
  rw [hs.domain_eq,pointRank_eq,pairRank_le_one_iff] at hu
  exact (hu.resolve_left hi).resolve_left hj

variable [IrreducibleSpace X] (hf : ∀ i, M.RegularInCharts L (f i))
include hf

theorem exists_pattern (Y : Subvariety X) :
    ∃ x ∈ (Y : Set X), Pattern f Y (values f x) := by
  let C := ⋃ i, ⋃ j, (fun Z : Subvariety Plane => edge f i j ⁻¹' (Z : Set Plane)) '' smallSpecial
  have hc : C.Countable := countable_iUnion fun _ => countable_iUnion fun _ =>
    countable_smallSpecial.image _
  letI := M.locallyCompactSpace_points
  let C' := {E ∈ C | ¬ (Y : Set X) ⊆ E}
  obtain ⟨x,hx,hn⟩ := M.exists_avoiding_countable Y (hc.mono (show C' ⊆ C from fun _ h => h.1)) (by
    rintro E ⟨hE,hu⟩
    obtain ⟨i,j,Z,_,rfl⟩ := mem_iUnion₂.mp hE
    exact ⟨Z.isClosed.preimage ((hf i).segreMk (hf j)).continuous,hu⟩)
  have he (i j : I) (Z : Subvariety Plane) (hZ : Z ∈ smallSpecial)
      (hz : edge f i j x ∈ (Z : Set Plane)) : (Y : Set X) ⊆ edge f i j ⁻¹' (Z : Set Plane) := by
    by_contra hh
    exact hn ⟨_,⟨mem_iUnion₂.mpr ⟨i,j,Z,hZ,rfl⟩,hh⟩,hz⟩
  refine ⟨x,hx,?_,?_⟩
  · intro i hi y hy
    have hs : SpecialCurve (verticalCurve (f i x)) := Or.inl ⟨_,hi,rfl⟩
    have h := he i i _ hs.dimension_special.2 ⟨rfl,mem_univ _⟩ hy
    exact congrArg coord (show f i y = f i x from h.1)
  intro i j h
  obtain ⟨G,h₁,h₂,hr⟩ := graph_of_match (coord_notMem _) (coord_notMem _) h
  have hw : G.center = edge f i j x :=
    ProjectiveModel.Product.ext (coord_injective h₁) (coord_injective h₂)
  exact ⟨G,hr,he i j _ (G.dimension_special hr).2 (hw ▸ G.mem_hull)⟩

end
end ZilberPink.Legendre.Factors
