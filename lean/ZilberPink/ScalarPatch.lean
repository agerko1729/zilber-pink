import ZilberPink.ScalarChart
import ZilberPink.NeatTranslateGraph

/-!
# Boundary and level-four exclusions in one chart
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ScalarChart

open MvPolynomial
variable {A : ModelObj} (F : ScalarChart A)

open Legendre.NeatMarker

abbrev Index (A : ModelObj) := Fin (A.n+1) × Fin 44

def scalar (x : A.X) : Vec (A.n+1) := Fin.cons (eval (A.M.chart F.j x) F.p)⁻¹ (A.M.chart F.j x)

variable (v : Index A → ℂ)

def shift (x : A.X) (i : Index A) := F.scalar x i.1 + v i

def source := {x | x ∈ F.patch ∧ ∀ i, F.shift v x i ∈ valid}

theorem valid_div (a b : ℂ) (hb : b ≠ 0) :
    a / b ∈ valid ↔ a * (b^2+a^2) * (b^2-a^2) ≠ 0 := by
  have h : den (a/b) = (b^2+a^2)^2 / b^4 := by unfold den; field_simp
  have h' : den (a/b) - num (a/b) = (b^2-a^2)^2 / b^4 := by unfold den num; field_simp; ring
  rw [valid_iff,h',h]
  simp [num,hb,and_assoc]

abbrev Pol (A : ModelObj) := MvPolynomial (Fin A.n) ℂ

private def term (i : Index A) : Pol A :=
  (Fin.cons 1 (fun j => F.p * MvPolynomial.X j) : Fin (A.n+1) → Pol A) i.1 + C (v i) * F.p

private theorem eval_term {x : A.X} (hx : x ∈ F.patch) (i : Index A) :
    F.shift v x i = eval (A.M.chart F.j x) (F.term v i) / eval (A.M.chart F.j x) F.p := by
  have h := hx.2
  obtain ⟨j,l⟩ := i
  cases j using Fin.cases <;> simp [shift,scalar,term] <;> field_simp

theorem open_source : IsOpen (F.source v) := by
  let W (q : Pol A) := {x | A.M.rep x F.j ≠ 0 ∧ eval (A.M.chart F.j x) q ≠ 0}
  have ho (q : Pol A) : IsOpen (W q) := by
    have h := (A.M.isClosed_chart_equation F.j q).isOpen_compl
    simpa only [compl_setOf,Classical.not_imp] using h
  let q (i : Index A) := F.term v i * (F.p^2+(F.term v i)^2) * (F.p^2-(F.term v i)^2)
  have he : F.source v = W F.p ∩ ⋂ i, W (q i) := by
    ext x
    rw [mem_inter_iff,mem_iInter]
    refine and_congr_right fun hx => forall_congr' fun i => ?_
    change F.shift v x i ∈ valid ↔ A.M.rep x F.j ≠ 0 ∧ eval (A.M.chart F.j x) (q i) ≠ 0
    rw [F.eval_term v hx i,valid_div _ _ hx.2]
    simp only [q,map_mul,map_add,map_pow,map_sub,and_iff_right hx.1]
  rw [he]
  exact (ho F.p).inter (isOpen_iInter_of_finite fun i => ho (q i))

end ScalarChart
end
end ZilberPink.Coordinates
