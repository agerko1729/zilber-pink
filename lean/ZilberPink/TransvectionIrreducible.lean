import ZilberPink.TransvectionPeriod
import ZilberPink.MLSmooth
import ZilberPink.ScottIrreducible
import ZilberPink.ABKMonodromy

/-!
# Every rank-two system of positive period dimension has irreducible complex monodromy
-/

namespace ZilberPink.Coordinates

open Set Module

private theorem commutes_on_line {A B : Mat 2} {U : Submodule ℂ (Vec 2)} (h : finrank ℂ U = 1)
    (ha : MapsTo A.mulVec U U) (hb : MapsTo B.mulVec U U) {v : Vec 2} (hv : v ∈ U) :
    (A*B).mulVec v = (B*A).mulVec v := by
  by_cases hn : v = 0
  · simp only [hn,Matrix.mulVec_zero]
  have hu : (⟨v,hv⟩ : U) ≠ 0 := fun he => hn (congrArg Subtype.val he)
  obtain ⟨a,he⟩ := exists_smul_eq_of_finrank_eq_one h hu (⟨A.mulVec v,ha hv⟩ : U)
  obtain ⟨b,hf⟩ := exists_smul_eq_of_finrank_eq_one h hu (⟨B.mulVec v,hb hv⟩ : U)
  have hA : A.mulVec v = a • v := congrArg Subtype.val he.symm
  have hB : B.mulVec v = b • v := congrArg Subtype.val hf.symm
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hA,hB,Matrix.mulVec_smul,Matrix.mulVec_smul,hA,hB,smul_comm]

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M 2) (hs : M.Smooth) (z : X)

include hs in
theorem irreducible_two_of_infinite (hinf : ¬ (V.monodromyGroup z : Set (RationalChange 2)).Finite) :
    Scott.Irreducible (V.piMatrices (M.point z)) := by
  intro U hU
  by_cases hu : U = ⊥
  · exact .inl hu
  by_cases hu' : U = ⊤
  · exact .inr hu'
  have ht : ∀ e ∈ V.monodromyGroup z, MapsTo e.l.mulVec U U := by
    rintro _ ⟨δ,rfl⟩
    exact hU (.fromPath (.mk δ))
  obtain ⟨Q,hQ,hq⟩ := V.monodromy_complement hs z U ht
  have hr : finrank ℂ U + finrank ℂ Q = 2 := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq U Q
    rw [hQ.sup_eq_top,hQ.inf_eq_bot,finrank_top,finrank_bot,add_zero] at he
    simpa only [finrank_pi,Fintype.card_fin] using he.symm
  have huv : finrank ℂ U ≠ 0 := fun he => hu (Submodule.finrank_eq_zero.mp he)
  have hqv : finrank ℂ Q ≠ 0 := by
    intro he
    apply hu'
    simpa [Submodule.finrank_eq_zero.mp he] using hQ.sup_eq_top
  have hhU : finrank ℂ U = 1 := by omega
  have hhQ : finrank ℂ Q = 1 := by omega
  have hc : ∀ a b : V.monodromyGroup z, a*b=b*a := by
    intro a b
    apply Subtype.ext
    apply RationalChange.eq_of_left_eq
    change a.val.l * b.val.l = b.val.l * a.val.l
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨u,hu',w,hw,rfl⟩ := Submodule.mem_sup.mp (hQ.sup_eq_top.ge (Submodule.mem_top (x := v)))
    rw [Matrix.mulVec_add,Matrix.mulVec_add,commutes_on_line hhU (ht _ a.property) (ht _ b.property) hu',
      commutes_on_line hhQ (hq _ a.property) (hq _ b.property) hw]
  letI := isSolvable_of_comm hc
  exact False.elim (hinf (V.finite_monodromy_of_virtually_solvable hs z le_rfl (by simp)))

include hs in
theorem irreducible_two_of_period (hp : 0 < V.data.p (whole X)) :
    Scott.Irreducible (V.piMatrices (M.point z)) :=
  V.irreducible_two_of_infinite hs z (fun h => hp.ne' (V.period_eq_zero_of_finite_monodromy_smooth hs h))

theorem HasUnipotentLoop.irreducible {V : Variation M 2} {W : Variation M s} {x : X}
    (h : V.HasUnipotentLoop W x) (hs : M.Smooth) (z : X) :
    Scott.Irreducible (V.piMatrices (M.point z)) :=
  V.irreducible_two_of_period hs z (h.positive_period hs)

end Variation
end ZilberPink.Coordinates
