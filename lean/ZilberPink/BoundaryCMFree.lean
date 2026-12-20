import ZilberPink.RealCMSupport

/-!
# Closed loci with at most two coordinates outside a finite set of singular moduli
-/

namespace ZilberPink.Legendre.RealCM.Boundary

open Function Set Filter
open scoped Topology
noncomputable section

open CuspBalance Coordinates
variable {k : ℕ}

open Factors ModelObj TriangleCusp AffineLine
variable {Y : Subvariety (power k).X}

def FewFree (C : Set ℂ) (v : Vec k) : Prop :=
  ∃ F : Finset (Fin k), F.card ≤ 2 ∧ ∀ l ∉ F, v l ∈ C

def slab (C : Set ℂ) (k : ℕ) := {x : (power k).X | FewFree C (js (origin.slot line k) x)}

theorem slab_closed {C : Set ℂ} (hC : C.Finite) : IsClosed (slab C k) := by
  classical
  have hh (i : Fin k) (c : ℂ) : IsClosed {x | js (origin.slot line k) x i = c} := by
    let Q : Poly k := MvPolynomial.X i - MvPolynomial.C c
    have h := (AffinePrincipal.closed_zero (1 : PrimeChart.Pol k) one_ne_zero Q).preimage (regular_invariants k).continuous
    simpa only [preimage_setOf_eq,Function.comp_apply,invariants,into,AffinePrincipal.back_into,Q,
      map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] using h
  have he (i : Fin k) : IsClosed {x | js (origin.slot line k) x i ∈ C} := by
    have ht : {x | js (origin.slot line k) x i ∈ C} = ⋃ c ∈ C, {x | js (origin.slot line k) x i = c} := by
      ext; simp
    rw [ht]
    exact hC.isClosed_biUnion fun c _ => hh i c
  simp only [slab,FewFree,setOf_exists]
  apply isClosed_iUnion_of_finite
  intro F
  by_cases hf : F.card ≤ 2
  · simp only [hf,true_and,setOf_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => he l
  simp only [hf,false_and,setOf_false,isClosed_empty]

theorem FewFree.rank {C : Set ℂ} (hc : C ⊆ jInvariant '' exceptional) {u : Vec k}
    (hu : ∀ i, u i ∉ twice) (h : FewFree C (jInvariant ∘ u)) : (parameterClasses u).ncard ≤ 2 := by
  obtain ⟨F,hF,he⟩ := h
  have hd : {i | u i ∉ exceptional} ⊆ (F : Set _) := by
    intro i hi
    by_contra hn
    obtain ⟨z,hz,hj⟩ := hc (he i hn)
    exact hi (ShiftPlane.exceptional_of_conjugate hz (hu i) (σ:=RingEquiv.refl _) hj)
  unfold parameterClasses
  exact (ncard_image_le (toFinite _)).trans ((ncard_le_ncard hd).trans (by simpa using hF))

theorem slab_rank {C : Set ℂ} (hc : C ⊆ jInvariant '' exceptional) {x : (power k).X}
    (hx : x ∈ slab C k) : (joint k).V.pointOrbitRank x ≤ 2 := by
  rw [rank_ordinary]
  exact_mod_cast FewFree.rank hc (u:=values (origin.slot line k) x) (fun _ => coord_notMem _) hx

end
end ZilberPink.Legendre.RealCM.Boundary
