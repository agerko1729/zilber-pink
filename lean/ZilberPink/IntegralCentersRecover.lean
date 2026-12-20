import ZilberPink.LowFamilyMeagre
import ZilberPink.IntegralCentersLift

/-!
# Recovery of integral presentations at a nearby point of the same marked level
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

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

include H in
theorem HodgeChart.recover_integral_near (hx : IsAlgebraic ℚ x.val) :
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t →
      ∃ J : Vec (h+r*r) → Vec n, Tendsto J (𝓝 (unmark N (C.g t))) (𝓝 t) ∧
        ∀ᶠ y in 𝓝 (unmark N (C.g t)), Specialization.Specializes (source C t) (base h r y) →
          IntegralAt W v x.val y → BettiLevel S C W Q e V N (J y) ∧ source C (J y) = base h r y := by
  filter_upwards [good C,H.correct hx,eventually_eventually_nhds.mpr H.return_level,H.integral_level] with t ht hc hr hi hl
  obtain ⟨L,hL,he⟩ := lift_unmarked H.marking H.mark ht
  obtain ⟨K,hK,hf⟩ := hc hl
  refine ⟨K ∘ L,hK.comp hL,?_⟩
  filter_upwards [he,hL.eventually hr,hL.eventually hf] with y he hm hf hs ha
  obtain ⟨hg,hb⟩ := he hs
  have h := hm ((H.returnsIntegral_iff hg).mpr ha)
  obtain ⟨hu,hv⟩ := hf (h.trans (hr.self_of_nhds (hi hl)).symm)
  exact ⟨hu,hv.trans hb⟩

/-- Isolation is on the projection, with the initial frame free. No
arithmetic relation on that frame is imposed on the competitors. -/
def IsolatedData (W : Slots d l → Ring h) (v : Vec h → Fin l → ℂ) (z : ℂ) (b : Vec (h+r*r)) : Prop :=
  IntegralAt W v z b ∧ ∀ᶠ y in 𝓝 b, Specialization.Specializes (base h r b) (base h r y) →
    IntegralAt W v z y → base h r y = base h r b

theorem countable_isolatedData (W : Slots d l → Ring h) (v : Vec h → Fin l → ℂ) (z : ℂ) :
    (base h r '' {y | IsolatedData W v z y}).Countable := by
  apply LowerDimension.Small.countable (d := 1) _ le_rfl
  apply ProjectionPatches.small_of_specialization
  intro y hy
  let g : Vec 0 → Vec h := fun _ => base h r y
  refine ⟨g '' univ,LowerDimension.Small.image Nat.zero_lt_one analyticOnNhd_const,?_⟩
  filter_upwards [hy.2] with u hu ha hs
  exact ⟨0,mem_univ _,(hu (specializes_base hs) ha.1).symm⟩


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
