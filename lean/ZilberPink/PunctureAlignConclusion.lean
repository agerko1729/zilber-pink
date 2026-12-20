import ZilberPink.PunctureAlignChart

/-!
# Arithmetic isolation and persistence for markings with local simultaneous alignment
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

variable {b : ℕ} {y : Vec (size d l b q+r*r)}
    (hp : BasedPresentation (primary d l b q) (polesOf d l b q) V x y)

include hp in
theorem BasedPresentation.adjustable_of_motion (hm : MotionAligns V x) :
    Adjustable (primary d l b q) (polesOf d l b q) x.val y := by
  obtain ⟨S,hs,hg⟩ := exists_generating_loops P x
  obtain ⟨k,⟨C⟩⟩ := Specialization.exists_chart y
  have hu : ContinuousAt (polesOf d l b q ∘ base (size d l b q) r) y :=
    (continuous_pi fun _ => continuous_apply _).continuousAt
  exact hp.adjustable_of_chart hs hg (fun σ => (punctures_act σ _).trans (congrArg (Finset.image σ) hp.poles))
    hu (hp.chart_aligned (C:=C) (fun _ => rfl) hu hm hs)

include hp in
theorem BasedPresentation.algebraic_of_motion (hm : MotionAligns V x)
    (hi : IsolatedData (primary d l b q) (polesOf d l b q) x.val y) :
    ∀ i, IsAlgebraic ℚ (base (size d l b q) r y i) :=
  hi.algebraic_of_conjugates (hp.adjustable_of_motion hm)

theorem MotionAligns.persistent (hm : MotionAligns V x) (hx : IsAlgebraic ℚ x.val)
    (hs : S.Finite) (hg : Generates S) {u : Vec q} (hu : Injective u) (he : Finset.univ.image u = P) :
    ∀ᶠ y in 𝓝 u, Specialization.Specializes u y → Carries V x S (Finset.univ.image y) := by
  obtain ⟨d,Y,Z,T,e,b,L,N,n,D,R,hR,H⟩ := exists_hodge_chart V x hx u
  letI := hR
  exact Exceptional.persistent_adjusted H hx hs hg hu he (H.based.adjustable_of_motion hm)


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
