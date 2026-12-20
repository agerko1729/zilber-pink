import ZilberPink.FreeChartGeneric

/-!
# Reconstructing a point of the relation chart under changes of free coordinates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace FreeCoordinates

open Specialization MvPolynomial
local notation "K" => algebraicClosure ℚ ℂ
variable {h n : ℕ} (I : Finset (Fin h)) {p x y z : Vec h}

def Same (x y : Vec h) := ∀ i, i ∉ I → x i = y i

variable {I}

theorem Same.symm (h : Same I x y) : Same I y x := fun i hi => (h i hi).symm

theorem Same.fill (h : Same I x y) : FreeCoordinates.fill I x y = y := by
  funext i
  by_cases hi : i ∈ I
  · exact if_pos hi
  exact (if_neg hi).trans (h i hi)

theorem same_fill (x y : Vec h) : Same I x (fill I x y) :=
  fun _ hi => (if_neg hi).symm

variable (C : Specialization.Chart p n)

def retract (y : Vec h) := y ∘ C.idx - p ∘ C.idx

theorem retract_continuous : Continuous (retract C) :=
  (continuous_pi fun i => continuous_apply (C.idx i)).sub continuous_const

def Good (C : Specialization.Chart p n) (a : Vec n) :=
  ContinuousAt C.g a ∧ retract C (C.g a) = a ∧ (∀ᶠ t in 𝓝 a, Specialization.Specializes p (C.g t)) ∧
    ∀ᶠ y in 𝓝 (C.g a), Specialization.Specializes p y → C.g (retract C y) = y

theorem good : ∀ᶠ a in 𝓝 0, Good C a := by
  have ht : Tendsto C.g (𝓝 0) (𝓝 p) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  filter_upwards [C.analytic.eventually_analyticAt,C.coords,eventually_eventually_nhds.mpr C.lands,
    ht.eventually (eventually_eventually_nhds.mpr C.recover)] with a ha hc hl hr
  exact ⟨ha.continuousAt,by rw [retract,hc,add_sub_cancel_left],hl,hr⟩

variable {C} {a b : Vec n}

theorem Good.move (H : Saturated I p) (ha : Good C a) (hb : Good C b)
    {F : Vec h → Vec h} (hF : ContinuousAt F (C.g a)) (he : F (C.g a) = C.g b)
    (hI : ∀ y, Same I y (F y)) :
    ∃ L : Vec n → Vec n, Tendsto L (𝓝 a) (𝓝 b) ∧ ∀ᶠ t in 𝓝 a, C.g (L t) = F (C.g t) := by
  let L := retract C ∘ F ∘ C.g
  have ht : Tendsto (F ∘ C.g) (𝓝 a) (𝓝 (C.g b)) := by
    simpa only [Function.comp_apply,he] using (hF.comp ha.1).tendsto
  have hd := (retract_continuous C).tendsto (C.g b)
  rw [hb.2.1] at hd
  refine ⟨L,hd.comp ht,?_⟩
  filter_upwards [ha.2.2.1,ht.eventually hb.2.2.2] with t h₁ h₂
  apply h₂
  have hh := H (C.g t) (F (C.g t)) h₁
  rw [(hI _).fill] at hh
  exact hh

end FreeCoordinates
end
end ZilberPink.Coordinates
