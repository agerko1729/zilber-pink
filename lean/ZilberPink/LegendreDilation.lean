import ZilberPink.LegendrePeriod
import ZilberPink.MTDirectSum

/-!
# Elliptic periods along lines through the parameter pair (1/2,1/2)
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

namespace Dilation

open AffineLine
variable {c : ℂ}

def lower (c : ℂ) : ℂ := 1/2 - (1/2)/c
def upper (c : ℂ) : ℂ := 1/2 + (1/2)/c
def poles (c : ℂ) : Finset ℂ := {0,1,lower c,upper c}

def left (c : ℂ) : Parameter (model (poles c)) :=
  shifted (poles c) 0 (by simp [poles]) (by simp [poles])

theorem left_f (x : Space (poles c)) : (left c).f x = coord x := sub_zero _

def right (h : c ≠ 0) : Parameter (model (poles c)) where
  f x := 1/2 + c*(coord x - 1/2)
  nonzero x he := by
    apply coord_notMem x
    have hp : coord x = lower c := by
      unfold lower
      field_simp
      linear_combination 2*he
    rw [hp]
    simp [poles]
  ne_one x he := by
    apply coord_notMem x
    have hp : coord x = upper c := by
      unfold upper
      field_simp
      linear_combination 2*he
    rw [hp]
    simp [poles]
  continuous := continuous_const.add (continuous_const.mul
    ((continuous_subtype_val.comp (classicalLine _).symm.continuous).sub continuous_const))
  analytic _ g hg := by
    have ha := (left c).analytic _ g hg
    simp only [Function.comp_def,left_f] at ha
    exact analyticAt_const.add (analyticAt_const.mul (ha.sub analyticAt_const))

def center (h : c ≠ 0) : Space (poles c) := of (1/2) (by
  have hn : (1/2:ℂ)/c ≠ 0 := div_ne_zero (by norm_num) h
  simp only [poles,Finset.mem_insert,Finset.mem_singleton,lower,upper]
  rintro (he | he | he | he)
  · norm_num at he
  · norm_num at he
  · apply hn
    linear_combination he
  · apply hn
    linear_combination -he)

def system (h : c ≠ 0) : Variation (model (poles c)) 4 :=
  (left c).variation.directSum (right h).variation rfl

end Dilation
end
end ZilberPink.Legendre
