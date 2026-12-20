import ZilberPink.FreeMarkingChart
import ZilberPink.InfinitesimalPacket

/-!
# Separate the initial frame from the normalized connection coefficients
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

variable {b : ℕ} {W : Space d l} {U : Fin l → ℂ} {y : Vec b} {L : Mat r}

def payload (W : Space d l) (U : Fin l → ℂ) (y : Vec b) := assemblePacket (setMark W 0) U y

def slot (z : Vec (Fintype.card (Packet d l b))) (i : Packet d l b) := z (Fintype.equivFin _ i)

def payloadSystem (d : Fin r → ℤ) (l b : ℕ) (z : Vec (Fintype.card (Packet d l b))) : Space d l :=
  fun i => slot z (.inl i)

def payloadPoles (d : Fin r → ℤ) (l b : ℕ) (z : Vec (Fintype.card (Packet d l b))) (i : Fin l) :=
  slot z (.inr (.inl i))

variable (D : Specialization.Chart (pack (payload W U y) L) n)

theorem source_center : source D 0 = payload W U y := by rw [source,Function.comp_apply,D.center,base_pack]

theorem slot_center (i : Packet d l b) :
    slot (source D 0) i = Sum.elim (setMark W 0) (Sum.elim U y) i := by
  rw [source_center,slot,payload,assemblePacket,Function.comp_apply,Equiv.symm_apply_apply]

theorem slot_regular (i : Packet d l b) :
    RegularOverAlgebraics D.g (fun t => slot (source D t) i) := FrameTuple.regular_base _ _ D.g _

theorem poles_center : payloadPoles d l b (source D 0) = U := funext fun i => slot_center D (.inr (.inl i))

theorem active_center : active D (payloadSystem d l b) 0 = setMark W L := by
  have he : payloadSystem d l b (source D 0) = setMark W 0 := funext fun i => slot_center D (.inl i)
  change setMark (payloadSystem d l b (source D 0)) (FrameTuple.matrix _ _ (D.g 0)) = _
  rw [he,D.center,matrix_pack]
  funext i
  rcases i with i | j | ⟨i,j⟩ <;> rfl

/-- The vacant marking slots in the base tuple stay identically
zero. They impose no additional algebraicity assumption. -/
theorem vacant : ∀ᶠ a in 𝓝 0, framePart (payloadSystem d l b (source D a)) = 0 := by
  have hz (i j : Fin r) := (slot_regular D (.inl (.inr (.inr (i,j))))).eventually_zero D.relations
    (slot_center D (.inl (.inr (.inr (i,j)))))
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hz i))] with a ha
  exact Matrix.ext fun i j => ha i j

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
