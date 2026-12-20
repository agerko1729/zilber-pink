import ZilberPink.RealizedFamilyEnds
import ZilberPink.ArithmeticLevelClosure

/-!
# Separation relative to the closure of the original parameter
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
    {f : Vec h → Vec q}

include H in
theorem HodgeChart.level_closure (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) :
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t →
      levelClosure (returnsAndForm S C W Q e) (f ∘ source C) t = parameterClosure (f (source C 0)) := by
  have h := H.separation.1.closure_eq (f := f ∘ source C) hf
  filter_upwards [h] with t ht hL
  exact ht ((H.level.eq_iff t).mpr hL)

/-- No algebraicity of the marked frame is needed. The unmarked
arithmetic tuple must be on the specified level, and the claimed
variation must persist at its ends. The lower bound tests the
closure of the original parameter, even if that is transcendental. -/
theorem HodgeChart.separated (hf : ∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) :
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → H.supports t → H.atEnds t →
    (∀ i, IsAlgebraic ℚ (source C t i)) →
      ∃ᶠ y in 𝓝 t, BettiLevel S C W Q e V N y ∧ H.supports y ∧
        Separation.SeparatedOn (parameterClosure (f (source C 0))) (f (source C y)) := by
  filter_upwards [H.separation.2 q f hf,H.level_closure hf,H.ends_iff] with t hs hh he hL hV hE ht
  apply ((hs ht).and_eventually ((he hL hV).mp hE)).mono
  rintro y ⟨⟨hy,hp⟩,hv⟩
  have hl := (hL.eq_iff y).mp hy
  exact ⟨hl,hv hl,(hh hL) ▸ hp⟩

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
