import ZilberPink.TensorMotionFamily

/-!
# Using finitely many members of a joint coefficient algebra
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open Matrix AffineLine PathCover Infinitesimal ConjugateReturn HodgeSum Tannakian PlaneVariation LogDegree Equations.Filtered
namespace MovingSystem
variable {P : Finset ℂ} {x : punctured P} {r s : ℕ} (S : MovingSystem x r) (T : MovingSystem x s)
local notation "G" => FundamentalGroup (punctured P) x

open ScottMotion

theorem exists_system {V : Variation (model P) r} (hV : OmitsDisks V x) :
    ∃ R : MovingSystem x r, R.Pieces ∧ R.betti = V.loopMatrices (classicalLine P) x := by
  obtain ⟨F⟩ := (V.planeAtlas (line_curve P)).exists_splitting
  let C := Global.realization F.frame
  have h := normalSplit_of_splitting F
  exact ⟨ofRealization x C h,pieces C h hV,betti_eq x C h⟩

theorem exists_joint {I : Type} {d : I → ℕ} (V : ∀ i, Variation (model P) (d i))
    (ha : ∀ i, OmitsDisks (V i) x) {f : G → ℂ}
    (hf : f ∈ joint (fun i => (V i).loopMatrices (classicalLine P) x)) :
    ∃ (n : ℕ) (R : MovingSystem x n), R.Pieces ∧ f ∈ coefficients R.betti := by
  unfold joint at hf
  induction hf using Algebra.adjoin_induction with
  | mem _ hj =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hj
    obtain ⟨R,hR,he⟩ := exists_system (ha i)
    refine ⟨_,R,hR,?_⟩
    rw [he]
    exact entry_mem _ _
  | algebraMap c =>
    obtain ⟨R,hR,_⟩ := exists_system (V:=emptyVariation (model P) 0) (x:=x) (EllipticMotion.of_rank_zero rfl)
    exact ⟨_,R,hR,(Tannakian.coefficients _).algebraMap_mem c⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨_,U,hu,hf⟩ := h₁
    obtain ⟨_,W,hw,hg⟩ := h₂
    exact ⟨_,U.plus W,U.plus_pieces W hu hw,(Tannakian.coefficients _).add_mem (U.left_le_plus W hf) (U.right_le_plus W hg)⟩
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨_,U,hu,hf⟩ := h₁
    obtain ⟨_,W,hw,hg⟩ := h₂
    exact ⟨_,U.plus W,U.plus_pieces W hu hw,(Tannakian.coefficients _).mul_mem (U.left_le_plus W hf) (U.right_le_plus W hg)⟩

end MovingSystem
end
end ZilberPink.Fuchsian
