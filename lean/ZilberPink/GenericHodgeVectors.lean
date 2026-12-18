import ZilberPink.HodgeBasisSemantics
import ZilberPink.ChosenPolarization
import ZilberPink.ImageConclusion
import ZilberPink.PathContinuation

/-!
# Generic Hodge vectors by parallel transport

At a generic point we can choose paths within the subvariety from
every point to the generic fiber. The intersection of the transported
integral Hodge sets is exactly the set in that fiber. The same holds
for their complex spans. On a subvariety with local parametrizations
everywhere we may intersect over all paths within the subvariety.
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Z : Subvariety X} {x y : X}

/-- Integral vectors at the source transported into the target marking. -/
def hodgeAlong (γ : Path (M.point y) (M.point x)) (m k : ℕ) (p : ℤ) : Set (Word r m k → ℂ) :=
  (rho m k (V.transportChange γ).l).mulVec '' hodgeVectors V.weight V.label (V.H y y) m k p

theorem hodgeAlong_eq (γ : Path (M.point y) (M.point x)) (m k : ℕ) (p : ℤ) :
    V.hodgeAlong γ m k p =
      hodgeVectors V.weight V.label (V.transportedFrame γ).val m k p :=
  image_hodgeVectors (V.transportChange γ) (V.transportChange_integral γ) _ _ _ _ _ _

theorem pointGroup_transportedFrame (γ : Path (M.point y) (M.point x)) :
    pointGroup V.weight V.label (V.transportedFrame γ).val =
      (V.transportChange γ).act '' V.markedGroup y y :=
  ((V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)).symm

theorem group_inclusion_iff_hodgeAlong (γ : Path (M.point y) (M.point x)) :
    (V.transportChange γ).act '' V.markedGroup y y ⊆ V.markedGroup x x ↔
      ∀ m k p, hodgeVectors V.weight V.label (V.H x x) m k p ⊆ V.hodgeAlong γ m k p := by
  simp only [hodgeAlong_eq, ← V.pointGroup_transportedFrame γ]
  exact pointGroup_subset_iff_hodgeVectors (V.polarized_transportedFrame γ) (V.polarized x x (V.covers x))

theorem hodgeAlong_eq_of_group_eq (γ : Path (M.point y) (M.point x))
    (h : (V.transportChange γ).act '' V.markedGroup y y = V.markedGroup x x)
    (m k : ℕ) (p : ℤ) :
    V.hodgeAlong γ m k p = hodgeVectors V.weight V.label (V.H x x) m k p := by
  rw [hodgeAlong_eq]
  exact hodgeVectors_eq_of_pointGroup_eq (V.polarized_transportedFrame γ) (V.polarized x x (V.covers x))
    ((V.pointGroup_transportedFrame γ).trans h) m k p

theorem basisHeight_transportedFrame_of_group_eq (γ : Path (M.point y) (M.point x))
    (h : (V.transportChange γ).act '' V.markedGroup y y = V.markedGroup x x) (m k : ℕ) :
    basisHeight V.weight V.label (V.transportedFrame γ).val m k =
      basisHeight V.weight V.label (V.H x x) m k :=
  basisHeight_eq_of_pointGroup_eq (V.polarized_transportedFrame γ) (V.polarized x x (V.covers x))
    ((V.pointGroup_transportedFrame γ).trans h) m k

/-- Any choice of paths carrying the source groups into the target group
works simultaneously for all tensor formats. -/
theorem hodgeAlong_inter (hx : x ∈ (Z : Set X))
    (γ : (y : (Z : Set X)) → Path (M.point y.val) (M.point x))
    (hg : ∀ y, (V.transportChange (γ y)).act '' V.markedGroup y.val y.val ⊆ V.markedGroup x x)
    (m k : ℕ) (p : ℤ) :
    (⋂ y, V.hodgeAlong (γ y) m k p) = hodgeVectors V.weight V.label (V.H x x) m k p ∧
      (⨅ y, Submodule.span ℂ (V.hodgeAlong (γ y) m k p)) =
        Submodule.span ℂ (hodgeVectors V.weight V.label (V.H x x) m k p) := by
  let z : (Z : Set X) := ⟨x, hx⟩
  have he : (V.transportChange (γ z)).act '' V.markedGroup x x = V.markedGroup x x :=
    ((V.transportChange (γ z)).image_eq_iff_finrank_eq
      (V.markedGroup_rational (V.covers x)) (V.polarized x x (V.covers x)).basis (hg z)).mpr rfl
  have h := V.hodgeAlong_eq_of_group_eq (γ z) he m k p
  have hi (y : (Z : Set X)) := (V.group_inclusion_iff_hodgeAlong (γ y)).mp (hg y) m k p
  exact ⟨Subset.antisymm ((iInter_subset _ z).trans h.le) (subset_iInter hi),
    le_antisymm ((iInf_le _ z).trans (Submodule.span_mono h.le))
      (le_iInf fun y => Submodule.span_mono (hi y))⟩

variable {V}

theorem GenericByPaths.exists_hodgeAlong_inter (hx : V.GenericByPaths Z x) :
    ∃ γ : (y : (Z : Set X)) → Path (M.point y.val) (M.point x),
      (∀ y, range (γ y) ⊆ M.value ⁻¹' (Z : Set X)) ∧ ∀ m k p,
        (⋂ y, V.hodgeAlong (γ y) m k p) = hodgeVectors V.weight V.label (V.H x x) m k p ∧
          (⨅ y, Submodule.span ℂ (V.hodgeAlong (γ y) m k p)) =
            Submodule.span ℂ (hodgeVectors V.weight V.label (V.H x x) m k p) := by
  choose γ hγ hg using fun y : (Z : Set X) => hx.2 y.val y.property
  exact ⟨γ, hγ, V.hodgeAlong_inter hx.1 γ (fun y => image_subset_iff.mpr (hg y))⟩

theorem genericByPaths_iff_hodgeAlong_inter :
    V.GenericByPaths Z x ↔ x ∈ (Z : Set X) ∧
      ∃ γ : (y : (Z : Set X)) → Path (M.point y.val) (M.point x),
        (∀ y, range (γ y) ⊆ M.value ⁻¹' (Z : Set X)) ∧ ∀ m k p,
          (⋂ y, V.hodgeAlong (γ y) m k p) = hodgeVectors V.weight V.label (V.H x x) m k p := by
  constructor
  · intro hx
    obtain ⟨γ, hγ, hg⟩ := hx.exists_hodgeAlong_inter
    exact ⟨hx.1, γ, hγ, fun m k p => (hg m k p).1⟩
  · rintro ⟨hx, γ, hγ, hg⟩
    have hi (y : (Z : Set X)) : (V.transportChange (γ y)).act '' V.markedGroup y.val y.val
        ⊆ V.markedGroup x x := by
      apply (V.group_inclusion_iff_hodgeAlong (γ y)).mpr
      intro m k p
      rw [← hg]
      exact iInter_subset _ y
    exact ⟨hx, fun y hy => ⟨γ ⟨y, hy⟩, hγ ⟨y, hy⟩, image_subset_iff.mp (hi ⟨y, hy⟩)⟩⟩

variable [IrreducibleSpace X]

theorem GenericByPaths.hodgeAlong_inter_all (hx : V.GenericByPaths Z x)
    (hp : ∀ y ∈ (Z : Set X), ∃ d, Nonempty (M.LocalPlot (Z : Set X) y d)) (m k : ℕ) (p : ℤ) :
    (⋂ (y : X) (γ : Path (M.point y) (M.point x)) (_ : range γ ⊆ M.value ⁻¹' (Z : Set X)),
      V.hodgeAlong γ m k p) = hodgeVectors V.weight V.label (V.H x x) m k p := by
  have hm : V.dimPointLie x = V.data.g Z := by
    obtain ⟨y, hy, hmax⟩ := (V.group_isGreatest Z).1
    obtain ⟨γ, _, hg⟩ := hx.2 y hy
    have ht : y ∈ V.transported x (V.markedGroup x x) :=
      ⟨y, V.covers y, V.transportChange γ, V.transportChange_integral γ, V.transportChange_isometry γ, hg⟩
    exact le_antisymm ((V.group_isGreatest Z).2 ⟨x, hx.1, rfl⟩)
      (hmax.symm.le.trans (V.transported_rank (V.markedGroup_rational (V.covers x)) ht))
  ext v
  simp only [mem_iInter]
  constructor
  · intro h
    have hg : range (Path.refl (M.point x)) ⊆ M.value ⁻¹' (Z : Set X) := by
      rintro _ ⟨_, rfl⟩
      exact hx.1
    have he := h x (.refl _) hg
    simpa only [hodgeAlong_eq, transportedFrame, transportChange_refl_l, one_mul] using he
  · intro hv y γ hγ
    have ht : ParametrizedAlong Z γ := fun t => hp _ (hγ ⟨t, rfl⟩)
    exact (V.group_inclusion_iff_hodgeAlong γ).mp (V.group_inclusion_along ht hm) m k p hv

end ZilberPink.Coordinates.Variation
