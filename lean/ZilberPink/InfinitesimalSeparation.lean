import ZilberPink.InfinitesimalLevelClosure

/-!
# Separated points on projected isomonodromy germs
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
variable {q k : ℕ} {f : Vec n → Vec q} {a : Vec n}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {M : Vec n → Y}

open Separation

/-- The dependence on the algebraic starting tuple is explicit.
Any supplied marking coordinates are included in this hypothesis. -/
def ArithmeticLeaves (C : Specialization.Chart p n) (M : Vec n → Y) :=
  ∀ (q : ℕ) (f : Vec n → Vec q), (∀ i, RegularOverAlgebraics C.g (fun t => f t i)) →
    Projected C M f ∧ ∀ᶠ a in 𝓝 0, (∀ i, IsAlgebraic ℚ (C.g a i)) →
      ∃ᶠ t in 𝓝 a, M t = M a ∧ SeparatedOn (levelClosure M f a) (f t)

theorem arithmetic_leaves [FiniteDimensional ℂ Y] {I : Type} [Fintype I] {A : Vec n → Matrix I (Fin n) ℂ}
    (hc : C.Regular) (hm : AnalyticAt ℂ M 0) (hA : ArithmeticKernel.Regular C A)
    (he : ∀ᶠ t in 𝓝 0, (fderiv ℂ M t).toLinearMap.ker = (A t).mulVecLin.ker) :
    ArithmeticLeaves C M := by
  intro q f hf
  have ha : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun i => (hf i).analyticAt C.analytic
  refine ⟨projected_leaves hA hm he ha (regular_jacobian hc hf),?_⟩
  have hC := projected_leaves hA hm he C.analytic (regular_jacobian hc (chart_coordinate C))
  obtain ⟨k,s,hs⟩ := projected_slices hc hm hC
  filter_upwards [hs,C.analytic.eventually_analyticAt,eventually_all.mpr (fun i => nearby_regular (hf i))]
    with a hs ha hf hx
  obtain ⟨b,hb⟩ := hs
  have ht : Tendsto b (𝓝 0) (𝓝 a) := hb.2.1 ▸ hb.1.continuousAt.tendsto
  exact hb.separated ha hx (fun i => hf i k b ht)

/-- A fixed set of moving loop tests works simultaneously for all
regular projections. The separated points for a given starting
presentation have exactly the same tuple of framed returns. -/
theorem monodromy_leaves (hc : C.Regular) (hg : ∀ i, RegularOverAlgebraics C.g (fun t => g t i))
    (hu : ∀ i, RegularOverAlgebraics C.g (fun t => u t i))
    (h : OnProfile g u 0) (he : punctures u 0 = P) (x : punctured P) (hx : IsAlgebraic ℚ x.val) :
    ∃ (S : Set (Path x x)) (_ : Fintype S), ArithmeticLeaves C (returns S g) ∧
      ProductChart (returns S g) 0 ∧ ∀ᶠ t in 𝓝 (0 : Vec n), OnProfile g u t ∧
        MovingTests (punctures u t) x S ∧ AnalyticAt ℂ (returns S g) t ∧
        (fderiv ℂ (returns S g) t).toLinearMap.ker = (tangentMap g x.val t).ker := by
  obtain ⟨S,hS,hp,ht⟩ := chart_leaves hc hg hu h he x hx
  letI := hS
  obtain ⟨A,hA,hid⟩ := regular_tangent hc hg hu hx h.frame
  refine ⟨S,hS,?_,hp,ht⟩
  apply arithmetic_leaves hc ht.self_of_nhds.2.2.1 hA
  filter_upwards [ht] with t ht
  rw [hid]
  exact ht.2.2.2

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
