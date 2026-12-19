import ZilberPink.BBTSquareFrame
import ZilberPink.BBTModularFunctions

/-!
# Separation of ordered modular period classes
-/

namespace ZilberPink.Legendre.ModularSquare

open Coordinates HodgeSum Set
noncomputable section

def frameJ (C : Mat 4) : Vec 2 :=
  ![Modular.projectedJ (projLeft 2 2) label C,Modular.projectedJ (projRight 2 2) label C]

def component (v : upper) (i : Fin 2) : UpperCharts.Flags :=
  ⟨UpperCharts.frame (v.val i) 0,UpperCharts.frame_flag (v.property i)⟩

variable {C E : Mat 4} {v : Vec 2}

theorem Displays.fst (h : Displays C v) :
    Modular.Displays (projLeft 2 2) label C (component ⟨v,h.1⟩ 0) := by
  unfold Modular.Displays
  rw [h.2,show (projLeft 2 2).q.mulVec = left from funext (MTQuotient.byIndex_mulVec _)]
  ext u
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ((mem_step ..).mp hw).1
  intro hu
  refine ⟨Fin.append u 0,(mem_step ..).mpr ?_,left_append ..⟩
  rw [left_append,right_append]
  exact ⟨hu,zero_in_columnSpace ..⟩

theorem Displays.snd (h : Displays C v) :
    Modular.Displays (projRight 2 2) label C (component ⟨v,h.1⟩ 1) := by
  unfold Modular.Displays
  rw [h.2,show (projRight 2 2).q.mulVec = right from funext (MTQuotient.byIndex_mulVec _)]
  ext u
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ((mem_step ..).mp hw).2
  intro hu
  refine ⟨Fin.append 0 u,(mem_step ..).mpr ?_,right_append ..⟩
  rw [left_append,right_append]
  exact ⟨zero_in_columnSpace ..,hu⟩

theorem Displays.frameJ (h : Displays C v) (i : Fin 2) :
    ModularSquare.frameJ C i = Modular.frameJ (component ⟨v,h.1⟩ i).val := by
  fin_cases i
  · exact h.fst.projectedJ
  · exact h.snd.projectedJ

theorem Displays.frameJ_eq (h : Displays C v) (i : Fin 2) :
    ModularSquare.frameJ C i = Delta.J (v i) + 768 := by
  rw [h.frameJ,Modular.frameJ,component,UpperCharts.slope_frame]

theorem mk_eq_of_frameJ (C E : Flags) {u v : Vec 2}
    (hu : Displays C.val u) (hv : Displays E.val v) (he : frameJ C.val = frameJ E.val) :
    PolarizedQuotient.mk level C = PolarizedQuotient.mk level E := by
  have hm (i : Fin 2) : ∃ e ∈ Modular.level, ∀ p, step UpperCharts.label (UpperCharts.frame (v i) 0) p =
      step UpperCharts.label (e.l * UpperCharts.frame (u i) 0) p := by
    have hh := (hu.frameJ i).symm.trans ((congrFun he i).trans (hv.frameJ i))
    obtain ⟨e,he,h⟩ := (PolarizedQuotient.mk_eq_iff Modular.level _ _).mp
      ((Modular.mk_eq_iff_frameJ _ _).mpr hh)
    exact ⟨e,he,fun p => (h p).trans (columnSpace_mul ..).symm⟩
  obtain ⟨e,he,he'⟩ := hm 0
  obtain ⟨f,hf,hf'⟩ := hm 1
  refine (PolarizedQuotient.mk_eq_iff level _ _).mpr ⟨e.blockChange f,⟨e,he,f,hf,rfl⟩,fun p => ?_⟩
  rw [hv.2,hu.2]
  have h := step_block_eq (he' p) (hf' p)
  rw [← block_mul] at h
  exact h.trans (columnSpace_mul ..)

end
end ZilberPink.Legendre.ModularSquare
