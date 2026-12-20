import ZilberPink.ClosedFamilyGaugeClosure
import ZilberPink.ArithmeticProjectionPrefix
import ZilberPink.MovingPuncturesIsolated

/-!
# Persistence on the pole relation locus from nearby coefficient conjugates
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

open LowerDimension

theorem distinct_near {u : Vec q} (hi : Injective u) : ∀ᶠ y in 𝓝 u, Injective y := by
  have h (i j : Fin q) : ∀ᶠ y in 𝓝 u, y i = y j → i = j := by
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    have hn : u i ≠ u j := fun h => he (hi h)
    have hh : ∀ᶠ y in 𝓝 u, y i ≠ y j :=
      (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).mem_nhds hn
    exact hh.mono fun _ ht h => (ht h).elim
  exact eventually_all.mpr fun i => eventually_all.mpr (h i)

theorem nearby_carries {b : Vec n} {u : Vec q} (hi : Injective u) (he : Finset.univ.image u = P)
    (hs : S.Finite) (hg : Generates S) (π : Fin q → Fin n) (hc : b ∘ π = u)
    (hu : ∀ᶠ y in 𝓝 b, (∃ σ : ArithmeticAut, σ ∘ b = y) → Carries V x S (Finset.univ.image (y ∘ π))) :
    ∀ᶠ y in 𝓝 u, Specialization.Specializes u y → Carries V x S (Finset.univ.image y) := by
  let T := {y : Vec q | Carries V x S (Finset.univ.image y)}
  let f := fun y : Vec n => y ∘ π
  have hf : Continuous f := continuous_pi fun i => continuous_apply (π i)
  have hh := closed_on_specializations (x:=b) ((isClosed_closure (s:=T)).preimage hf)
    (hu.mono fun _ h hs => subset_closure (h hs))
  obtain ⟨g,hA,hb,hp⟩ := lift_projection b π
  rw [hc] at hA hb hp
  have ht : Tendsto g (𝓝 u) (𝓝 b) := hb ▸ hA.continuousAt.tendsto
  filter_upwards [hp,ht.eventually hh,distinct_near hi,hg.moving hs hi he] with y hy hh hi hm hz
  obtain ⟨hq,he⟩ := hy hz
  have hd : g y ∘ π ∈ closure T := hh hq
  rw [he] at hd
  exact Carries.of_closure_general hs hm hi hd


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
