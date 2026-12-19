import ZilberPink.RiemannModelSeparate
import ZilberPink.ParameterCurveModel

/-!
# The vanishing ideal of the coordinate image is prime
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}
    (S : Sheets π)

open Coordinates Characters.Equation
namespace CoordinatesOn
variable {S} {n : ℕ} (F : S.CoordinatesOn n)

def pos (x : Ω) : Vec (n+1) := Fin.cons (π x).val (F.v x)

theorem pos_inj : Injective F.pos := by
  intro x y h
  exact F.separates x y (Subtype.ext (congrFun h 0)) (funext fun j => congrFun h j.succ)

theorem controlled_pos (i : Fin (n+1)) : S.Controlled (fun x => F.pos x i) := by
  cases i using Fin.cases with
  | zero => exact S.controlled_z
  | succ j => exact F.controlled j

theorem cont : Continuous F.pos := continuous_pi fun i => (F.controlled_pos i).continuous

theorem analytic_pos (x : Ω) : ∃ g : ℂ → Vec (n+1), AnalyticAt ℂ g (π x).val ∧
    ∀ᶠ y in 𝓝 x, F.pos y = g (π y).val := by
  choose a ha he using fun i => (F.controlled_pos i).germ x
  exact ⟨fun z i => a i z,analyticAt_pi_iff.mpr ha,
    (eventually_all.mpr he).mono fun _ h => funext h⟩

def ideal := MvPolynomial.vanishingIdeal ℂ (range F.pos)

theorem in_ideal (p : PrimeChart.Pol (n+1)) :
    p ∈ F.ideal ↔ ∀ x, MvPolynomial.eval (F.pos x) p = 0 :=
  ⟨fun h x => h _ ⟨x,rfl⟩,by rintro h _ ⟨x,rfl⟩; exact h x⟩

variable [ConnectedSpace Ω]

theorem prime : F.ideal.IsPrime := by
  constructor
  · intro he
    have hf : (1 : PrimeChart.Pol (n+1)) ∈ F.ideal := by rw [he]; trivial
    simpa using (F.in_ideal _).mp hf (Classical.arbitrary Ω)
  intro p q h
  by_cases hp : p ∈ F.ideal
  · exact Or.inl hp
  right
  rw [F.in_ideal] at hp h ⊢
  push Not at hp
  obtain ⟨x,hx⟩ := hp
  have hq := Controlled.polynomial F.controlled_pos q
  refine analytic_on_cover (continuous_subtype_val.comp S.cover.continuous)
    ((isOpen_punctured P).isOpenMap_subtype_val.comp S.cover.isOpenMap) hq.germ (b := x) ?_
  filter_upwards [(p.continuous_eval.comp F.cont).continuousAt.eventually_ne hx] with y hy
  have hh := h y
  rw [map_mul,mul_eq_zero] at hh
  exact hh.resolve_left hy

def spec : PrimeChart.Spec (n+1) := ⟨F.ideal,F.prime⟩

end CoordinatesOn

end Sheets

end
end ZilberPink.RiemannCover
