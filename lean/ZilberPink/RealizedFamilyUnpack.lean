import ZilberPink.RealizedFamilyAssemble

/-!
# Reading the marked filtered tuple at the center of the chart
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

variable {b k : ℕ} {I : Space d P.card} {Z T' : PolMat r} {y : Vec k} {L : Mat r}
    {R : Realization V (fun z => system d P.card (I,z))}
    (D : Specialization.Chart (pack (allData I (numbered P) b Z T' y) L) n)

theorem unpack_family (hQ : Profile 0 b Z) (hB : Profile 0 b T')
    (hm : R.C (AffineLine.of x.val x.property) x.val * N = L) (hN : N.det ≠ 0) :
    let O := primary d P.card b k
    let v := polesOf d P.card b k
    let K := family D O v x.val N
    punctures (v ∘ source D) 0 = P ∧ K.coeff 0 = (fun z => system d P.card (I,z)) ∧
      K.L 0 = R.C (AffineLine.of x.val x.property) x.val ∧
      (fun z => flags D (universalB d P.card b k) (0,z)) = evaluate T' ∧
      framePart (active D (basis O) 0) = L ∧ atBase (universalQ d P.card b k) (source D 0) = Z := by
  let O := primary d P.card b k
  let T := universalB d P.card b k
  let v := polesOf d P.card b k
  let K := family D O v x.val N
  have he : source D 0 = allData I (numbered P) b Z T' y := source_center D
  have hu : (v ∘ source D) 0 = numbered P := poles_center D
  have hp : punctures (v ∘ source D) 0 = P := by rw [punctures,hu,numbered_image]
  have hw : active D (basis O) 0 = setMark I L := by rw [show O = primary d _ _ _ from rfl,basis_primary];exact active_center D
  have hA : K.coeff 0 = fun z => system d P.card (I,z) := by
    funext z
    change system d _ (active D (basis O) 0,z) = _
    rw [hw,system_mark]
  have hF : (fun z => flags D T (0,z)) = evaluate T' := by
    funext z
    rw [flags,he,show T = universalB d _ _ _ from rfl,read_B hB]
  have hk : K.L 0 = R.C (AffineLine.of x.val x.property) x.val := by
    change framePart (active D (basis O) 0) * N⁻¹ = _
    rw [hw,frame_mark,← hm,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN),mul_one]
  exact ⟨hp,hA,hk,hF,by rw [hw,frame_mark],by rw [he,read_Q hQ]⟩

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
