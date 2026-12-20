import ZilberPink.PunctureMarksClosure
import ZilberPink.IntegralCentersPacket

/-!
# An integral frame at every nearby conjugate gives persistence of the Betti marking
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

/-- Conjugate the entire coefficient tuple in its actual initial frame.
An adjusted frame can depend on the conjugate and on the neighborhood. -/
def Adjustable (W : Slots d l → Ring h) (v : Vec h → Fin l → ℂ) (z : ℂ) (b : Vec (h+r*r)) :=
  ∀ U ∈ 𝓝 b, ∀ᶠ t in 𝓝 b, (∃ σ : ArithmeticAut, σ ∘ b = t) →
    ∃ y ∈ U, base h r y = base h r t ∧ IntegralAt W v z y

include H in
theorem HodgeChart.carries_adjusted (hx : IsAlgebraic ℚ x.val) (ha : Adjustable W v x.val (unmark N p))
    {R : Set (Path x x)} (hr : R.Finite) (hg : Generates R) :
    ∀ᶠ y in 𝓝 (unmark N p), (∃ σ : ArithmeticAut, σ ∘ unmark N p = y) →
      Carries V x R (punctures v (base h r y)) := by
  obtain ⟨J,hJ,hrec⟩ := (H.recover_integral_near hx).self_of_nhds H.level
  rw [C.center] at hJ hrec
  have hc : source C 0 = base h r (unmark N p) := by rw [source,Function.comp_apply,C.center,base_unmark]
  rw [hc] at hrec
  filter_upwards [ha _ (hrec.and (hJ.eventually (H.carries_equation R hr hg)))] with t ht hs
  obtain ⟨y,⟨hy,he⟩,ha,hi⟩ := ht hs
  have hh : Specialization.Specializes (base h r (unmark N p)) (base h r y) := by
    rw [ha]
    obtain ⟨σ,rfl⟩ := hs
    exact specializes_act σ _
  obtain ⟨hl,hb⟩ := hy hh hi
  rw [← ha,← hb]
  exact (he hl).carries

include H in
theorem HodgeChart.persistent_adjusted (hx : IsAlgebraic ℚ x.val) (ha : Adjustable W v x.val (unmark N p))
    (hv : ∀ σ : ArithmeticAut, punctures v (σ ∘ base h r (unmark N p)) = P.image σ)
    {R : Set (Path x x)} (hr : R.Finite) (hg : Generates R)
    {u : Vec q} (hu : Injective u) (he : Finset.univ.image u = P)
    (π : Fin q → Fin (h+r*r)) (hπ : unmark N p ∘ π = u) :
    ∀ᶠ y in 𝓝 u, Specialization.Specializes u y → Carries V x R (Finset.univ.image y) := by
  apply nearby_carries hu he hr hg π hπ
  filter_upwards [H.carries_adjusted hx ha hr hg] with y hy hs
  have hh := hy hs
  obtain ⟨σ,rfl⟩ := hs
  change Carries V x R (punctures v (σ ∘ base h r (unmark N p))) at hh
  rw [hv] at hh
  rwa [Function.comp_assoc,hπ,← Finset.image_image,he]


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
