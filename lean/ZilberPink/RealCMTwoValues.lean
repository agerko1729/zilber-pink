import ZilberPink.RealCMHypersurface
import ZilberPink.BBTSquareNodeArithmetic
import ZilberPink.AndreParametersOptima

/-!
# A closed locus on which the generic Hodge orbit has dimension at most two
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Factors ModelObj TriangleCusp AffineLine
variable {k : ℕ} {Y : Subvariety (power k).X}

def TwoValues (v : Vec k) : Prop := ∃ i j, ∀ l, v l = v i ∨ v l = v j

theorem TwoValues.rank {u : Vec k} (hu : ∀ i, u i ∉ twice) (h : TwoValues (jInvariant ∘ u)) :
    (parameterClasses u).ncard ≤ 2 := by
  obtain ⟨i,j,h⟩ := h
  let c (i : Fin k) := {l | PeriodMatch (u i) (u l)}
  have he : parameterClasses u ⊆ {c i,c j} := by
    rintro _ ⟨t,_,rfl⟩
    rcases h t with h | h
    · exact Or.inl ((same_class_iff (periods u) t i).mpr (ShiftPlane.periodMatch_of_eq (hu _) (hu _) h))
    exact Or.inr ((same_class_iff (periods u) t j).mpr (ShiftPlane.periodMatch_of_eq (hu _) (hu _) h))
  exact (ncard_le_ncard he).trans (by simpa using ncard_insert_le (c i) {c j})

def twoLocus (k : ℕ) := {x : (power k).X | TwoValues (js (origin.slot line k) x)}

theorem twoLocus_closed : IsClosed (twoLocus k) := by
  have hh (i j : Fin k) : IsClosed {x | js (origin.slot line k) x i = js (origin.slot line k) x j} := by
    let Q : Poly k := MvPolynomial.X i - MvPolynomial.X j
    have h := (AffinePrincipal.closed_zero (1 : PrimeChart.Pol k) one_ne_zero Q).preimage (regular_invariants k).continuous
    simpa only [preimage_setOf_eq,Function.comp_apply,invariants,into,AffinePrincipal.back_into,Q,
      map_sub,MvPolynomial.eval_X,sub_eq_zero] using h
  simp only [twoLocus,TwoValues,setOf_exists,setOf_forall,setOf_or]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => isClosed_iInter fun l =>
    (hh l i).union (hh l j)

theorem twoLocus_rank {x : (power k).X} (hx : x ∈ twoLocus k) : (joint k).V.pointOrbitRank x ≤ 2 := by
  rw [rank_ordinary]
  exact_mod_cast TwoValues.rank (u:=values (origin.slot line k) x) (fun _ => coord_notMem _) hx
end
end ZilberPink.Legendre.RealCM
