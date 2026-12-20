import ZilberPink.RealizedFamilyConditions
import ZilberPink.FilteredPacketVariation

/-!
# Assembling the central return, form and filtration calculations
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

variable [Fintype S]

theorem hodgeChart_of_central {A : ℂ → Mat r} {R : Realization V A} {L : Mat r} {Z T : PolMat r}
    (hD : C.Regular) (hN : N.det ≠ 0) (hI : Saturated (markingSlots h r) p)
    (hv : ∀ i, RegularOverAlgebraics C.g (fun t => v (source C t) i))
    (hp : punctures (v ∘ source C) 0 = P)
    (hA : (family C W v x.val N).coeff 0 = A)
    (hk : (family C W v x.val N).L 0 = R.C (AffineLine.of x.val x.property) x.val)
    (hF : (fun z => flags C B (0,z)) = evaluate T)
    (hf : FlatForm.Adapted R (evaluate T))
    (hl : framePart (active C (basis W) 0) = L)
    (hq : atBase Q (source C 0) = Z)
    (hret : ∀ γ : Path x x, returnMatrix A γ L =
      N⁻¹ * V.loopMatrices (AffineLine.classicalLine P) x (.fromPath (.mk γ)) * N)
    (hg : L.transpose * overPoles P e Z x.val * L = N.transpose * FlatForm.Q V (AffineLine.of x.val x.property) * N)
    (hG : ObservedSeparation S C (basis W) (gramData (atMark W Q e x.val)))
    (ht : ∀ᶠ t in 𝓝 0, OnProfile (active C (basis W)) (v ∘ source C) t ∧
      MovingTests (punctures (v ∘ source C) t) x S ∧ data C W Q B v V.label V.weight e t) :
    HodgeChart C W Q B v e V x N S := by
  refine ⟨hD,hN,hI,hv,hp,?_,?_,hG,ht⟩
  · rw [hA,hF,hk]
    exact ⟨R,rfl,hf⟩
  constructor
  · intro γ
    change returnMatrix ((family C W v x.val N).coeff 0) γ.val (framePart (active C (basis W) 0)) = _
    rw [hA,hl]
    exact hret γ.val
  change (framePart (active C (basis W) 0)).transpose * atMark W Q e x.val (source C 0) *
    framePart (active C (basis W) 0) = _
  rw [atMark_eq C W Q ht.self_of_nhds.1,hp,hl,hq]
  exact hg

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
