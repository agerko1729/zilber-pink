import ZilberPink.PunctureMarksPresentation
import ZilberPink.IntegralCentersPositive

/-!
# Every finite-monodromy marking persists on the nearby relation locus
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

namespace Exceptional

variable {y : Vec (h+r*r)} {z : ℂ}

variable {b : ℕ} {Y : Space d P.card} {Z T : PolMat r} {u : Vec q} {L : Mat r}
    {D : Specialization.Chart (pack (allData Y (numbered P) b Z T u) L) n}
    [Fintype S] (H : HodgeChart D (primary d P.card b q) (universalQ d P.card b q) (universalB d P.card b q)
      (polesOf d P.card b q) e V x N S)
    {R : Set (Path x x)} {s : Fin l → Fin q} {O : Set (Vec q)}

include H in
theorem persistent_adjusted (hx : IsAlgebraic ℚ x.val) (hr : R.Finite) (hg : Generates R)
    (hu : Injective u) (hp : Finset.univ.image u = P)
    (ha : Adjustable (primary d P.card b q) (polesOf d P.card b q) x.val
      (unmark N (pack (allData Y (numbered P) b Z T u) L))) :
    ∀ᶠ y in 𝓝 u, Specialization.Specializes u y → Carries V x R (Finset.univ.image y) := by
  let π := fun i : Fin q => Fin.castAdd (r*r) (entryIdx d P.card b q (.inr (.inr i)))
  apply H.persistent_adjusted hx ha (fun σ => (punctures_act σ _).trans (congrArg (Finset.image σ) H.based.poles)) hr hg hu hp π
  change aux d P.card b q (base _ _ (unmark N (pack (allData Y (numbered P) b Z T u) L))) = u
  rw [base_unmark,base_pack,aux_read]

theorem persistent_finite (hx : IsAlgebraic ℚ x.val) (hr : R.Finite) (hg : Generates R)
    (hu : Injective u) (hp : Finset.univ.image u = P) (hm : (group V x : Set (RationalChange r)).Finite) :
    ∀ᶠ y in 𝓝 u, Specialization.Specializes u y → Carries V x R (Finset.univ.image y) := by
  obtain ⟨d,Y,Z,T,e,b,L,N,n,D,S,hS,H⟩ := exists_hodge_chart V x hx u
  letI := hS
  exact persistent_adjusted H hx hr hg hu hp (H.based.adjustable_finite hx hm
    (fun σ => (punctures_act σ _).trans (congrArg (Finset.image σ) H.based.poles)))


end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
