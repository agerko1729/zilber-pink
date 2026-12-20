import ZilberPink.IntegerCertificateBlock
import ZilberPink.IntegerCertificateIdeal
import ZilberPink.FlagRank

/-!
# A finite minor test over the kernel of a ring homomorphism
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix Module
namespace LinearCertificate
variable {E F G T : Type} [Fintype E] [Fintype T]

variable [Fintype F] [Fintype G] {K : Type} [CommRing K] (φ : K →+* ℂ)

/-- A finite disjunction of nonmembership tests. -/
def MinorOutside (I : Ideal K) (M : Matrix F E K) (k : ℕ) : Prop :=
  ∃ (a : Fin k → F) (b : Fin k → E), (M.submatrix a b).det ∉ I

theorem minorOutside_iff (M : Matrix F E K) (k : ℕ) :
    MinorOutside (RingHom.ker φ) M k ↔ k ≤ (M.map φ).rank := by
  let g := (Fintype.equivFin F).symm
  let f := (Fintype.equivFin E).symm
  constructor
  · rintro ⟨a,b,h⟩
    have hd : ((M.map φ).submatrix a b).det ≠ 0 := by
      change (φ.mapMatrix (M.submatrix a b)).det ≠ 0
      rwa [←φ.map_det]
    rw [← (M.map φ).rank_submatrix g f]
    refine (FlagRank.rank_iff_minor _ k).mpr ⟨g.symm ∘ a,f.symm ∘ b,?_⟩
    have he : ((M.map φ).submatrix g f).submatrix (g.symm ∘ a) (f.symm ∘ b) =
        (M.map φ).submatrix a b := by ext i j; simp
    rwa [he]
  rw [← (M.map φ).rank_submatrix g f]
  intro h
  obtain ⟨a,b,hn⟩ := (FlagRank.rank_iff_minor _ k).mp h
  refine ⟨g ∘ a,f ∘ b,?_⟩
  change φ _ ≠ 0
  rw [φ.map_det]
  exact hn

/-- Compare the two matrices by minors of size at most the common
width. This is finite, including when a block has no rows. -/
def MinorTest (I : Ideal K) (A : Matrix F E K) (B : Matrix G E K) (D : Matrix G T K) : Prop :=
  ∀ k ≤ Fintype.card (E ⊕ T), MinorOutside I (fromBlocks A 0 B D) k ↔
    MinorOutside I (fromBlocks A 0 0 D) k

theorem minorTest_iff (A : Matrix F E K) (B : Matrix G E K) (D : Matrix G T K) :
    MinorTest (RingHom.ker φ) A B D ↔
      (A.map φ).mulVecLin.ker.map (B.map φ).mulVecLin ≤ (D.map φ).mulVecLin.range := by
  rw [block_iff]
  have hz {i j : Type} : (0 : Matrix i j K).map φ = 0 := Matrix.ext fun _ _ => map_zero φ
  unfold MinorTest
  simp only [minorOutside_iff,fromBlocks_map,hz]
  constructor
  · intro h
    exact le_antisymm ((h _ (rank_le_card_width _)).mp le_rfl) ((h _ (rank_le_card_width _)).mpr le_rfl)
  intro h k _
  rw [h]
end LinearCertificate
end
end ZilberPink.Coordinates
