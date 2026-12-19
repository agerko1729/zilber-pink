import ZilberPink.ConstantRank
import ZilberPink.Hodge
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Polynomial approximation of a holomorphic germ
-/

namespace ZilberPink.Coordinates.Jets

open Asymptotics Filter Module MvPolynomial
open scoped Topology
noncomputable section

variable {d : ℕ}

theorem bounded_diagonal (m : ℕ) (T : ContinuousMultilinearMap ℂ (fun _ : Fin m => Vec d) ℂ) :
    ∃ q : MvPolynomial (Fin d) ℂ, q.totalDegree ≤ m ∧ ∀ x, T (fun _ => x) = eval x q := by
  classical
  let e := Pi.basisFun ℂ (Fin d)
  let q := ∑ j : Fin m → Fin d, (∏ i, X (j i)) * C (T (fun i => e (j i)))
  refine ⟨q,?_,fun x => ?_⟩
  · apply totalDegree_finsetSum_le
    intro j _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,add_zero]
    exact (totalDegree_finsetProd _ _).trans_eq (by simp)
  have he : ∑ i, x i • e i = x := by simpa only [e,Pi.basisFun_repr] using e.sum_repr x
  have ht := T.toMultilinearMap.map_sum (fun (_ : Fin m) (i : Fin d) => x i • e i)
  simp only [he] at ht
  change T.toMultilinearMap (fun _ => x) = _
  rw [ht]
  simp only [q,map_sum,map_mul,map_prod,eval_X,eval_C]
  exact Finset.sum_congr rfl fun j _ => T.toMultilinearMap.map_smul_univ _ _

theorem exists_taylor {f : Vec d → ℂ} (hf : AnalyticAt ℂ f 0) (j : ℕ) :
    ∃ q : MvPolynomial (Fin d) ℂ, q.totalDegree ≤ j ∧
      (fun t => f t - eval t q) =O[𝓝 0] fun t => ‖t‖^(j+1) := by
  classical
  obtain ⟨p,hp⟩ := hf
  choose q hq he using fun m => bounded_diagonal m (p m)
  let Q := ∑ m ∈ Finset.range (j+1), q m
  have ht (x) : p.partialSum (j+1) x = eval x Q := by
    simp only [Q,map_sum,FormalMultilinearSeries.partialSum,he]
  refine ⟨Q,totalDegree_finsetSum_le (fun m hm => (hq m).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))),?_⟩
  simpa only [zero_add,ht] using hp.isBigO_sub_partialSum_pow (j+1)

theorem finrank_restrictDegree_le (d j : ℕ) :
    finrank ℂ (restrictDegree (Fin d) ℂ j) ≤ (j+1)^d := by
  let s : Set (Fin d →₀ ℕ) := {a | ∀ i, a i ≤ j}
  let f : s → Fin d → Fin (j+1) := fun v i => ⟨v.val i,Nat.lt_succ_of_le (v.property i)⟩
  have hi : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  letI := Fintype.ofInjective f hi
  let B : Basis s ℂ (restrictDegree (Fin d) ℂ j) := basisRestrictSupport ℂ s
  rw [finrank_eq_card_basis B]
  simpa using Fintype.card_le_of_injective f hi

end
end ZilberPink.Coordinates.Jets
