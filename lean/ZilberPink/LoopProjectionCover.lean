import ZilberPink.AffineLoopInput
import ZilberPink.CharacterComposite
import ZilberPink.AAGRestriction

/-!
# Push a finite covering down a projection over a principal open
-/

namespace ZilberPink.Coordinates.LoopProjection

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel MvPolynomial
variable {X : Type} [TopologicalSpace X]
    {n d k : ℕ} {M : ProjectiveModel X n} (G : M.CoverProjection d)

variable {Ω : Type} [TopologicalSpace Ω] (π : Ω → M.Points)

def base := {t : Vec d | eval t G.p ≠ 0}
def source := M.value ⁻¹' G.U
def space := π ⁻¹' source G

theorem open_base : IsOpen (base G) := isOpen_ne_fun G.p.continuous_eval continuous_const

def restrict : space G π → source G := fun u => ⟨π u.1,u.2⟩
def push : space G π → base G := G.proj ∘ restrict G π

theorem restrict_cover (hπ : IsCoveringMap π) : IsCoveringMap (restrict G π) := by
  refine PathCover.covering_restriction (j := ⟨Subtype.val,continuous_subtype_val⟩)
    (i := ⟨Subtype.val,continuous_subtype_val⟩) hπ Topology.IsEmbedding.subtypeVal Topology.IsEmbedding.subtypeVal
    (fun _ => rfl) ?_
  change range (Subtype.val : space G π → Ω) = π ⁻¹' range (Subtype.val : source G → M.Points)
  simp only [Subtype.range_val,space]

theorem push_cover (hπ : IsCoveringMap π) : IsCoveringMap (push G π) := by
  letI := (open_base G).locPathConnectedSpace
  exact Energy.Characters.covering_comp (PathCover.hasBasis_of_isOpen (open_base G)) G.cover (restrict_cover G π hπ)

omit [TopologicalSpace Ω] in
theorem push_finite (hf : ∀ x, (π ⁻¹' {x}).Finite) (t : base G) : (push G π ⁻¹' {t}).Finite := by
  refine ((G.finite t).biUnion (fun y _ =>
    (hf y.val).preimage (Subtype.val_injective (p := (· ∈ space G π))).injOn)).subset ?_
  exact fun u hu => mem_iUnion₂.mpr ⟨restrict G π u,hu,rfl⟩

end
end ZilberPink.Coordinates.LoopProjection
