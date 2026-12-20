import ZilberPink.RealizedFamilyConditions

/-!
# Positivity on compact subsets of a fiber of the joint Betti level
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
theorem HodgeChart.criterion : ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t →
    (family C W v x.val N).Admissible V.weight V.label (form V x) (flags C B) t ∧
    (Filtered.realized (family C W v x.val N) (flags C B) (punctures (v ∘ source C)) V x t ↔
      ∀ z, (family C W v x.val N).Polar V.weight V.label (form V x) (flags C B) t z) := by
  filter_upwards [H.regular_family,H.nearby] with t ha hf ht
  exact ⟨ht.admissible H.mark hf.2.1 hf.1 ha hf.2.2,ht.realized_iff H.mark hf.2.1 ha hf.2.2⟩

include H in
theorem HodgeChart.central_realized :
    Filtered.realized (family C W v x.val N) (flags C B) (punctures (v ∘ source C)) V x 0 :=
  (H.criterion.self_of_nhds H.level).2.mpr H.polar

include H in
/-- This statement applies at every nearby presentation of the
desired variation. The radius can depend on the compact set. -/
theorem HodgeChart.compact :
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t →
      Filtered.realized (family C W v x.val N) (flags C B) (punctures (v ∘ source C)) V x t →
      ∀ K : Set ℂ, IsCompact K → K ⊆ punctured (punctures (v ∘ source C) t) →
        ∀ᶠ y in 𝓝 t, BettiLevel S C W Q e V N y →
          ∀ z ∈ K, (family C W v x.val N).Polar V.weight V.label (form V x) (flags C B) y z := by
  let F := family C W v x.val N
  filter_upwards [H.regular_family,C.analytic.eventually_analyticAt,eventually_eventually_nhds.mpr H.criterion]
    with t ht hc hp hi hr K hk he
  letI : PathConnectedSpace (F.D t) := pathConnected_punctured _
  have h₀ := (hp.self_of_nhds hi).2.mp hr
  have h := ht.compact hk he (fun z _ => (flags_analytic hc B z).continuousAt) (fun z _ => h₀ z)
  filter_upwards [hp,h] with y hp h hy z hz
  exact h z hz (hp hy).1

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
