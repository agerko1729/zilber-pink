import ZilberPink.GaugeFamilyFull
import ZilberPink.GaugeFamilyIsolated

/-!
# Separation in one arithmetic dimension from non-isolation on the presented level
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

open GaugeFamily
variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

variable {k : ℕ} {f : Vec h → Vec q}

theorem HodgeChart.isolated_iff (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) :
    H.rank f = 0 ↔ ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → f (source C t) = f (source C 0) := by
  have h := H.separation.1.rank_zero (f := f ∘ source C) hf
  constructor
  · intro hz
    filter_upwards [h.mp hz] with t ht hl
    exact ht ((H.level.eq_iff t).mpr hl)
  intro hz
  apply h.mpr
  filter_upwards [hz] with t ht hl
  exact ht ((H.level.eq_iff t).mp hl)

/-- Non-isolation here concerns this one chart and this level,
not the union of all local Hodge loci. -/
theorem HodgeChart.separated_curve (D : Specialization.Chart (f (source C 0)) k) (hk : k ≤ 1)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i))
    (hm : ∃ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t ∧ f (source C t) ≠ f (source C 0)) :
    ∃ᶠ y in 𝓝 0, H.separatedPoint f y := by
  have hr : H.rank f ≠ 0 := by
    intro he
    obtain ⟨t,⟨ht,hn⟩,he⟩ := (hm.and_eventually ((H.isolated_iff hf).mp he)).exists
    exact hn (he ht)
  exact (H.separated_full D hf (hk.trans (Nat.one_le_iff_ne_zero.mpr hr))).1

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
