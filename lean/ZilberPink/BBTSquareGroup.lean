import ZilberPink.BBTLegendreGroup
import ZilberPink.LiftPairIntegral
import ZilberPink.MTDirectProjection

/-!
# Ordered product of two full modular groups
-/

namespace ZilberPink.Legendre.ModularSquare

open Coordinates HodgeSum
noncomputable section

abbrev label := Fin.append UpperCharts.label UpperCharts.label
abbrev form := block UpperCharts.form UpperCharts.form
abbrev Flags := polarizedFrames 1 label form

/-- The two lattices are ordered. There is no interchange of factors. -/
def level : Subgroup (RationalChange 4) where
  carrier := {g | ∃ e ∈ Modular.level, ∃ f ∈ Modular.level, e.blockChange f = g}
  one_mem' := ⟨1,Modular.level.one_mem,1,Modular.level.one_mem,RationalChange.eq_of_left_eq block_one⟩
  mul_mem' hg hk := by
    obtain ⟨e,he,f,hf,rfl⟩ := hg
    obtain ⟨g,hg,k,hk,rfl⟩ := hk
    refine ⟨e*g,Modular.level.mul_mem he hg,f*k,Modular.level.mul_mem hf hk,?_⟩
    exact RationalChange.eq_of_left_eq (block_mul e.l f.l g.l k.l).symm
  inv_mem' hg := by
    obtain ⟨e,he,f,hf,rfl⟩ := hg
    exact ⟨e⁻¹,Modular.level.inv_mem he,f⁻¹,Modular.level.inv_mem hf,RationalChange.eq_of_left_eq rfl⟩

theorem integral (g : RationalChange 4) (hg : g ∈ level) : g.integral := by
  obtain ⟨e,he,f,hf,rfl⟩ := hg
  exact RationalChange.blockChange_integral he.1 hf.1

theorem isometry (g : RationalChange 4) (hg : g ∈ level) (v u : Vec 4) :
    pairing form (g.l.mulVec v) (g.l.mulVec u) = pairing form v u := by
  obtain ⟨e,he,f,hf,rfl⟩ := hg
  change pairing (block UpperCharts.form UpperCharts.form) ((block e.l f.l).mulVec v) ((block e.l f.l).mulVec u) = pairing (block UpperCharts.form UpperCharts.form) v u
  rw [pairing_block,pairing_block,left_mulVec,left_mulVec,right_mulVec,right_mulVec,he.2,hf.2]

theorem project_fst (g : RationalChange 4) (hg : g ∈ level) :
    (projLeft 2 2).Respects g.l ∧ ∃ f ∈ Modular.level, (projLeft 2 2).l g.l = f.l := by
  obtain ⟨e,he,f,_,rfl⟩ := hg
  have h := project_left e.l f.l
  have hh := (projLeft 2 2).l_eq h
  exact ⟨h.trans (congrArg (· * (projLeft 2 2).q) hh.symm),e,he,hh⟩

theorem project_snd (g : RationalChange 4) (hg : g ∈ level) :
    (projRight 2 2).Respects g.l ∧ ∃ f ∈ Modular.level, (projRight 2 2).l g.l = f.l := by
  obtain ⟨e,_,f,hf,rfl⟩ := hg
  have h := project_right e.l f.l
  have hh := (projRight 2 2).l_eq h
  exact ⟨h.trans (congrArg (· * (projRight 2 2).q) hh.symm),f,hf,hh⟩

end
end ZilberPink.Legendre.ModularSquare
