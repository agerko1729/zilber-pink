import ZilberPink.CMHeightMarking
import ZilberPink.IntegralDomainGroup

/-!
# The full modular group as integral isometries of the reference lattice
-/

namespace ZilberPink.Legendre.Modular

open Coordinates UpperCharts
open scoped MatrixGroups
noncomputable section

def level : Subgroup (RationalChange 2) where
  carrier := {e | e.integral ∧ ∀ v u, pairing form (e.l.mulVec v) (e.l.mulVec u) = pairing form v u}
  one_mem' := by
    refine ⟨(rational_GL (r := 2)).integralPoints.one_mem.1,?_⟩
    simp
  mul_mem' he hf := by
    refine ⟨RationalChange.integral_comp he.1 hf.1,fun v u => ?_⟩
    rw [RationalChange.mul_l,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he.2,hf.2]
  inv_mem' {e} he := by
    refine ⟨⟨he.1.2,he.1.1⟩,fun v u => ?_⟩
    rw [RationalChange.inv_l,← he.2,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,e.lv,
      Matrix.one_mulVec,Matrix.one_mulVec]

theorem modularChange_mem (g : SL(2,ℤ)) : CM.modularChange g ∈ level :=
  ⟨CM.modularChange_integral g,CM.modularChange_isometry g⟩

theorem mem_level_iff (e : RationalChange 2) : e ∈ level ↔ ∃ g : SL(2,ℤ), e = CM.modularChange g := by
  constructor
  · intro he
    have hv := he.2 ![0,1] ![1,0]
    have hd : e.l.det = 1 := by
      simp [alternating] at hv
      rw [Matrix.det_fin_two]
      linear_combination hv
    choose t ht using he.1.1
    let A : CM.MatZ := t
    have hA : (Int.castRingHom ℂ).mapMatrix A = e.l := Matrix.ext ht
    have hdet : A.det = 1 := by
      apply Int.cast_injective (α := ℂ)
      change (Int.castRingHom ℂ) A.det = (Int.castRingHom ℂ) 1
      rw [RingHom.map_det,hA,hd,map_one]
    let g : SL(2,ℤ) := ⟨A,hdet⟩
    refine ⟨g,?_⟩
    have hl : e.l = (CM.modularChange g).l := hA.symm
    have heq : e.v = (CM.modularChange g).v := by
      rw [← mul_one e.v,← (CM.modularChange g).lv,← hl,← mul_assoc,e.vl,one_mul]
    generalize CM.modularChange g = f at *
    cases e
    cases f
    cases hl
    cases heq
    rfl
  rintro ⟨g,rfl⟩
  exact modularChange_mem g

end
end ZilberPink.Legendre.Modular
