import ZilberPink.FlagRank
import ZilberPink.GaugePolynomialBasic

/-!
# Testing the image of an injective linear map by polynomial equations
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

open Matrix
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {L : Matrix I J ℂ}

theorem rows_invertible (h : Injective L.mulVec) :
    ∃ s : J → I, (L.submatrix s id).det ≠ 0 := by
  have hh : LinearIndependent ℂ L.transpose.row := mulVec_injective_iff.mp h
  have hr : Module.finrank ℂ (Submodule.span ℂ (range L.row)) = Fintype.card J := by
    rw [← L.rank_eq_finrank_span_row,← rank_transpose L,hh.rank_matrix]
  obtain ⟨b,hb,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range L.row)
  let a := (Fintype.equivFin J).trans (finCongr hr.symm)
  choose s hs using fun j => hb (a j)
  have he : (L.submatrix s id).row = b ∘ a := funext hs
  have hk := linearIndependent_rows_iff_isUnit.mp (he.symm ▸ hi.comp _ a.injective)
  exact ⟨s,((isUnit_iff_isUnit_det _).mp hk).ne_zero⟩

/-- This equation is imposed for every row selection, including
singular square submatrices. It uses no denominators. -/
def ResidualZero (L : Matrix I J ℂ) (y : I → ℂ) :=
  ∀ s : J → I, (L.submatrix s id).det • y = L.mulVec ((L.submatrix s id).adjugate.mulVec (y ∘ s))

theorem exists_iff_residual (h : Injective L.mulVec) (y : I → ℂ) :
    (∃ u, L.mulVec u = y) ↔ ResidualZero L y := by
  constructor
  · rintro ⟨u,rfl⟩ s
    have he : L.mulVec u ∘ s = (L.submatrix s id).mulVec u := rfl
    rw [he,mulVec_mulVec u,adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul]
  intro ht
  obtain ⟨s,hs⟩ := rows_invertible h
  refine ⟨(L.submatrix s id).det⁻¹ • (L.submatrix s id).adjugate.mulVec (y ∘ s),?_⟩
  rw [mulVec_smul,← ht s,smul_smul,inv_mul_cancel₀ hs,one_smul]

end Infinitesimal
end
end ZilberPink.Fuchsian
