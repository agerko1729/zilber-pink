import ZilberPink.Spectrum.Presentations.Queries
import ZilberPink.Spectrum.Presentations.Readings

/-!
# Two fixed queries per expression

Use the same column numbering for the joint rows and the
equations. Their minors and scores depend only on the
expression. When there are no equations, the second weight
vanishes and we reuse the joint query. See Appendix A.2
of the manuscript.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter Thermal Thermal.Matrices
noncomputable section
variable {γ : Type} [Fintype γ]

namespace Expr
variable (e : Expr γ)

private def columns := Fintype.equivFin (Sigma e.tree.μ)
private def allRows := Fintype.equivFin (e.tree.I ⊕ Unit)
private def eqRows := Fintype.equivFin e.tree.I

private def pack {q : ℕ} (hq : 0 < q) (a : Matrix (Fin q) (Fin (Fintype.card (Sigma e.tree.μ))) ℚ)
    (hm : ∃ m, (Rows.minor a m).det ≠ 0) : Query γ where
  q := q
  positive := hq
  l := Fintype.card (Sigma e.tree.μ)
  operand j := (e.columns.symm j).1
  a := a
  pivot := hm.choose
  minor := hm.choose_spec
  score j := e.score (e.columns.symm j)

private def jointQuery : Query γ :=
  e.pack Fintype.card_pos (e.tree.jointMatrix e.columns e.allRows) (e.tree.joint_minor _ _)

def query : Bool → Query γ
  | false => e.jointQuery
  | true => if hp : 0 < Fintype.card e.tree.I then
      e.pack hp (e.tree.equationMatrix e.columns e.eqRows) (e.tree.equation_minor _ _)
    else e.jointQuery

end Expr

def Query.read (Q : Query γ) (W : Reading γ) (R : ℝ) :=
  limUnder atTop (W.eval.matrixLog W.positive W.nonneg W.h W.D W.e W.place
    (scored (Rows.original Q.a (W.W ∘ Q.operand)) (fun j => R*Q.score j) W.τ)) / R

theorem Reading.original_queries (W : Reading γ) (e : Expr γ) (R : ℝ) (hr : 0 < R) :
    W.data.original (e.tree.system W.d (fun i => R*e.score i) W.τ) / (W.d * R) =
      (Fintype.card (e.tree.I ⊕ Unit):ℝ) * (e.query false).read W R -
        Fintype.card e.tree.I * (e.query true).read W R := by
  let s i := R*e.score i
  let p {q} (a : Matrix (Fin q) (Fin (Fintype.card (Sigma e.tree.μ))) ℚ) :=
    limUnder atTop (W.eval.matrixLog W.positive W.nonneg W.h W.D W.e W.place
      (testMatrix W.W e.tree.μ e.columns a (s ∘ e.columns.symm) W.τ))
  let x := p (e.tree.jointMatrix e.columns e.allRows)
  let y := p (e.tree.equationMatrix e.columns e.eqRows)
  have hx : (e.query false).read W R = x/R := rfl
  have hy : (Fintype.card e.tree.I:ℝ) * (e.query true).read W R =
      Fintype.card e.tree.I * (y/R) := by
    by_cases hp : 0 < Fintype.card e.tree.I
    · rw [Expr.query, dif_pos hp]
      rfl
    simp [Nat.eq_zero_of_not_pos hp]
  have he : W.data.original (e.tree.system W.d s W.τ) =
      Fintype.card (e.tree.I ⊕ Unit)*W.d*x - Fintype.card e.tree.I*W.d*y :=
    Formula.original_tests W.eval W.positive W.nonneg W.pair W.h W.place W.D W.e W.W W.hW
      e.tree e.columns e.allRows e.eqRows s
  rw [he,hx,hy]
  have hd : (W.d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr W.dim.ne'
  field_simp

theorem Panel.original_queries {α : Type*} {L : Ultrafilter α} (P : Panel L γ) (e : Expr γ) (i : α) :
    (P.run e).original i =
      (Fintype.card (e.tree.I ⊕ Unit):ℝ) * (e.query false).read (P.read i) P.R -
        Fintype.card e.tree.I * (e.query true).read (P.read i) P.R :=
  (P.read i).original_queries e P.R P.pos

end
end ZilberPink.Spectrum.Presentation
