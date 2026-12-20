import ZilberPink.HodgePatchesReturn

/-!
# Continuation on a prescribed finite generating set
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

theorem Carries.continue {U : Finset ℂ} (h : Carries V x S U)
    {I : Type} {D : I → Finset ℂ} {l : Filter I} (hs : S.Finite)
    (hu : ∀ (T : Variation (AffineLine.model U) r) (y : punctured U), y.val = x.val →
      ∀ R : Set (Path y y), R.Finite → Generates R → ∀ᶠ t in l, Carries T y R (D t)) :
    ∀ᶠ t in l, Carries V x S (D t) := by
  obtain ⟨T,y,f,h⟩ := h
  filter_upwards [hu T y h.1 (f '' S) (hs.image _) h.2.2.2.2.1] with t ht
  obtain ⟨Z,z,g,he⟩ := ht
  exact ⟨Z,z,g ∘ f,h.comp he⟩

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

theorem HodgeChart.moving (T : Set (Path x x)) (ht : T.Finite) (hg : Generates T) :
    ∀ᶠ t in 𝓝 0, MovingTests (H.deleted t) x T := by
  have hv : ContinuousAt (v ∘ source C) 0 :=
    continuousAt_pi.mpr fun i => ((H.poles i).analyticAt C.analytic).continuousAt
  exact hv.eventually (hg.moving ht H.nearby.self_of_nhds.1.distinct H.central)

theorem HodgeChart.carries_prescribed (T : Set (Path x x)) (ht : T.Finite) (hg : Generates T) :
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t → Carries V x T (H.deleted t) := by
  filter_upwards [H.moving T ht hg,H.integral_match T ht,H.integral_level,H.supports_near] with t hs hm hi hv hl
  exact carries_of_realized (hv hl) hs (hm hs (hi hl))

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
