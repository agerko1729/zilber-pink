import ZilberPink.ZLMax
import ZilberPink.ZLImplicit

/-!
# Affine tangent equations and horizontal rows

Only the constrained rows of the completed Jacobian are
used. Append the given polynomial one-forms to them.
-/

namespace ZilberPink.Precision.Locus

open Filter MvPolynomial Coordinates Separation
noncomputable section

variable {n b k : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x z : ℕ → Vec n}
    {A : ℕ → Matrix (Fin b) (Fin n) (JetRing n)}
    {v : ℕ → Matrix (Fin n) (Fin k) ℂ} (M : MaximalSystem L u z)

def MaximalSystem.rows (A : ℕ → Matrix (Fin b) (Fin n) (JetRing n))
    (a : ℕ) : Matrix (Fin (n+b)) (Fin n) (JetRing n) :=
  Fin.append (fun i j => if i ∈ M.s then pderiv j (M.p a i) else 0) (A a)

theorem MaximalSystem.low_rows (hu : Tendsto u (L : Filter ℕ) atTop) (hA : LowMatrix L u A) :
    LowMatrix L u (M.rows A) := by
  apply lowMatrix_of_entries hu
  intro i j
  induction i using Fin.addCases with
  | left i =>
    simp only [rows,Fin.append_left]
    by_cases h : i ∈ M.s
    · simpa only [if_pos h] using (M.system.low i).pderiv hu j
    simpa only [if_neg h] using lowHeight_zero (I := Fin n) hu
  | right i =>
    simpa only [rows,Fin.append_right] using hA.entry i j

theorem MaximalSystem.sample_rows (hA : ∀ᶠ a in (L : Filter ℕ), systemAt A x a * v a = 0) :
    SampleRows L u (M.rows A) x z v := by
  intro i
  induction i using Fin.addCases with
  | left i =>
    by_cases h : i ∈ M.s
    · refine Or.inr ⟨_,M.system.low i,M.system.zero.mono fun a ha => ⟨ha i h,fun j => ?_⟩⟩
      simp [rows,h]
    left
    exact .of_forall fun a j => by simp [systemAt,Matrix.mul_apply,rows,h]
  | right i =>
    left
    filter_upwards [hA] with a ha j
    have he := congrFun (congrFun ha i) j
    simpa only [systemAt,Matrix.mul_apply,Matrix.map_apply,rows,Fin.append_right,Matrix.zero_apply] using he

theorem MaximalSystem.kernel_rows {a : ℕ} {w : Vec n}
    (hw : (systemAt (M.rows A) z a).mulVec w = 0) :
    (atPoint (M.p a) (z a)).mulVec w ∈ free M.s ∧ (systemAt A z a).mulVec w = 0 := by
  constructor
  · intro i hi
    have he := congrFun hw (Fin.castAdd b i)
    change (∑ j,eval (z a) (pderiv j (M.p a i)) * w j) = 0
    simpa only [Matrix.mulVec,dotProduct,systemAt,Matrix.map_apply,rows,Fin.append_left,if_pos hi,
      Pi.zero_apply] using he
  ext i
  have he := congrFun hw (Fin.natAdd n i)
  simpa only [Matrix.mulVec,dotProduct,systemAt,Matrix.map_apply,rows,Fin.append_right,Pi.zero_apply] using he

end
end ZilberPink.Precision.Locus
