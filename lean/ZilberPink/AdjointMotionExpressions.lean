import ZilberPink.AdjointMotionMoments
import ZilberPink.PeriodRationalConstructible
import ZilberPink.AdjointTraceAction
import ZilberPink.TensorDetector

/-! Constructible tests for monodromy, comparison of matrix actions and power traces. -/

namespace ZilberPink.AdjointMotion

open Set Matrix Coordinates Module
noncomputable section

open AffineTest MvPolynomial

variable {I : Type} {r s : ℕ} {F : (I → ℂ) → Mat r} {U : (I → ℂ) → Mat s}

def Entries (F : (I → ℂ) → Mat r) : Prop := ∀ i j, Expression (fun x => F x i j)

theorem Entries.matrix (h : Entries F) : ∃ A : Matrix (Fin r) (Fin r) (Poly I), ∀ x, (eval x).mapMatrix A = F x := by
  choose a ha using fun i j => h i j
  exact ⟨a,fun x => Matrix.ext fun i j => (ha i j x).symm⟩

theorem Entries.trace (h : Entries F) : Expression (fun x => (F x).trace) := Expression.sum (fun i => h i i)

theorem Entries.pow (h : Entries F) (n : ℕ) : Entries (fun x => F x ^ n) := by
  obtain ⟨T,ht⟩ := h.matrix
  intro i j
  refine ⟨(T^n) i j,fun x => ?_⟩
  change (F x ^ n) i j = ((eval x).mapMatrix (T^n)) i j
  rw [map_pow,ht]

theorem Entries.det (h : Entries F) : Expression (fun x => (F x).det) := by
  obtain ⟨T,ht⟩ := h.matrix
  exact ⟨T.det,fun x => by rw [(eval x).map_det,ht]⟩

theorem Entries.group {G : Set (Mat r)} (h : Entries F) (hG : RationalGroup G) : Test {x | F x ∈ G} := by
  obtain ⟨D,hD⟩ := hG.finite_equations
  have he (p : MvPolynomial (Fin r × Fin r) ℚ) :
      Expression (fun x => eval₂ (algebraMap ℚ ℂ) (fun ij => F x ij.1 ij.2) p) := by
    simpa only [eval_map] using
      Expression.polynomial (fun ij : Fin r × Fin r => h ij.1 ij.2) (p.map (algebraMap ℚ ℂ))
  have hh := (Test.eq h.det (Expression.const 0)).compl.inter
    (Test.forall' fun p : D => Test.eq (he p.val) (Expression.const 0))
  convert hh using 1
  ext x
  simpa only [mem_setOf_eq,mem_inter_iff,mem_compl_iff,Subtype.forall] using hD (F x)

theorem Entries.acts (E : IntegralEmbedding (r*r) s) (h : Entries F) (hu : Entries U) :
    Test {x | E.Acts (F x) (U x)} := by
  obtain ⟨T,hT⟩ := h.matrix
  obtain ⟨B,hB⟩ := hu.matrix
  have he (i j k) : Expression (fun x => E.actsTest (F x) (U x) i j k) := by
    refine ⟨E.actsTest T B i j k,fun x => ?_⟩
    change E.actsTest (F x) (U x) i j k = _
    rw [←hT,←hB]
    exact congrArg (fun M : Mat r => M j k) (E.actsTest_map (eval x) T B i)
  have hh := Test.forall' fun i => Test.forall' fun j => Test.forall' fun k => Test.eq (he i j k) (Expression.const 0)
  convert hh using 1
  ext x
  simp only [mem_setOf_eq,E.acts_iff,Matrix.ext_iff]
  rfl

end
end ZilberPink.AdjointMotion
