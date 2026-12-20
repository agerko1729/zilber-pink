import ZilberPink.FilteredPacket
import ZilberPink.FilteredPolynomialLevels
import ZilberPink.FreeMarkingPresentation

/-!
# Joint levels for the normalized system, adapted frame and horizontal form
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

variable {b k : ℕ} {U : Fin l → ℂ} {Q B : PolMat r} {y : Vec k} {L : Mat r}

def polesOf (d : Fin r → ℤ) (l b k : ℕ) := payloadPoles d l (count r b k)

theorem common_bound (Q B : PolMat r) : ∃ b : ℕ, Profile 0 b Q ∧ Profile 0 b B := by
  let f := fun i : Fin r × Fin r => (Q i.1 i.2).natDegree + (B i.1 i.2).natDegree
  obtain ⟨b,hb⟩ := (Set.finite_range f).bddAbove
  have h i j : (Q i j).natDegree + (B i j).natDegree ≤ b := hb ⟨(i,j),rfl⟩
  refine ⟨b,?_,?_⟩ <;> intro i j _ <;> have := h i j <;> simp only [Pi.zero_apply,add_zero,sub_zero] <;> omega

variable {W : Space d P.card} (D : Specialization.Chart (pack (allData W (numbered P) b Q B y) L) n)

theorem packet_leaves (hc : D.Regular) (hI : Saturated (markingSlots _ r) (pack (allData W (numbered P) b Q B y) L))
    (hQ : Profile 0 b Q) (hB : Profile 0 b B) (hL : L.det ≠ 0)
    (hs : scalarPart W = polePolynomial P) (hn : NormalSplit P (fun t => system d P.card (W,t)) d)
    (hf : FilteredData P a u (fun t => system d P.card (W,t)) e Q B) (hx : IsAlgebraic ℚ x.val) :
    LeafChart D (primary d P.card b k) (universalQ d P.card b k) (universalB d P.card b k)
      (polesOf d P.card b k) a u e x := by
  let g := active D (basis (primary d P.card b k))
  let v := polesOf d P.card b k
  let q := v ∘ source D
  have hu : q 0 = numbered P := poles_center D
  have hw : g 0 = setMark W L := by unfold g;rw [basis_primary];exact active_center D
  have he : punctures q 0 = P := by rw [punctures,hu,numbered_image]
  have hg : OnProfile g q 0 := by
    constructor
    · rw [hu]; exact numbered_injective
    · rw [hw,frame_mark];exact hL
    · rw [hw,he,scalar_mark];exact hs
    · rw [hw,he]; exact hn
  refine filtered_leaves hc hI (fun i => slot_regular D (.inr (.inl i))) hg he ?_ hx
  have h₀ : source D 0 = allData W (numbered P) b Q B y := source_center D
  change FilteredData (punctures q 0) a u (fun z => system d P.card (g 0,z)) e _ _
  rw [he,hw,h₀,read_Q hQ,read_B hB]
  exact hf

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
