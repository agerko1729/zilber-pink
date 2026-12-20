import ZilberPink.FreeChartLevels
import ZilberPink.ArithmeticLevelClosure
import ZilberPink.QPGeneric

/-!
# Separated points are dense near a generic point of its arithmetic closure
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open ConstantRank
variable {q k : ℕ} {f : Vec n → Vec q}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Vec n → Y}

open FreeCoordinates

theorem mem_parameterClosure {x y : Vec q} :
    y ∈ parameterClosure x ↔ Specialization.Specializes x y := by
  constructor
  · intro h p he
    rw [MvPolynomial.eval₂_eq_eval_map] at he ⊢
    exact h _ (Chow.algebraic_map p) he
  intro h p hp he
  obtain ⟨u,rfl⟩ := Chow.exists_algebraic_lift hp
  rw [← MvPolynomial.eval₂_eq_eval_map] at he ⊢
  exact h u he

theorem constant_leaves (hc : C.Regular) : ArithmeticLeaves C (fun _ => (0:ℂ)) := by
  let A : Vec n → Matrix (Fin n) (Fin n) ℂ := fun _ => 0
  have hA : ArithmeticKernel.Regular C A := by
    intro i j
    change RegularOverAlgebraics C.g (fun _ => 0)
    simpa only [Rat.cast_zero] using (ArithmeticKernel.regular_rat (C := C) 0)
  apply arithmetic_leaves hc analyticAt_const hA
  filter_upwards [] with t
  ext v
  simp [A]

theorem separated_parameter (x : Vec q) : ∃ᶠ y in 𝓝 x, Separation.SeparatedOn (parameterClosure x) y := by
  obtain ⟨n,C,hC⟩ := Specialization.exists_regular_chart x
  have H := constant_leaves hC
  have h := (H _ _ (chart_coordinate C)).2
  have he := H.closure_eq (chart_coordinate C)
  have ht := C.analytic.continuousAt.tendsto
  rw [C.center] at ht he
  intro hn
  have ha : ∃ᶠ t in 𝓝 (0 : Vec n), ∀ i, IsAlgebraic ℚ (C.g t i) :=
    ((good C).self_of_nhds.approx (I := Finset.univ) (by simp)).mono fun _ h => h.1
  obtain ⟨t,ha,h,he,hn⟩ := (ha.and_eventually (h.and (he.and (eventually_eventually_nhds.mpr (ht.eventually hn))))).exists
  obtain ⟨y,⟨_,hy⟩,hn⟩ := ((h ha).and_eventually hn).exists
  exact hn ((he rfl) ▸ hy)

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
