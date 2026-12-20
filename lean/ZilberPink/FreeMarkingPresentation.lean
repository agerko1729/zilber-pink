import ZilberPink.FreeMarkingPacket

/-!
# Saturated marking charts for any normalized presentation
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

theorem free_presentation (W : Space d P.card) (hs : scalarPart W = polePolynomial P)
    (hn : NormalSplit P (fun t => system d P.card (W,t)) d)
    (x : punctured P) (hx : IsAlgebraic ℚ x.val) (extra : Vec b) :
    ∃ (L : Mat r) (n : ℕ) (D : Specialization.Chart (pack (payload W (numbered P) extra) L) n),
      L.det ≠ 0 ∧ D.Regular ∧ Saturated (markingSlots _ r) (pack (payload W (numbered P) extra) L) ∧
        MarkedChart D (payloadSystem d P.card b) (payloadPoles d P.card b) x := by
  obtain ⟨L,hL,hI⟩ := exists_free_mark (payload W (numbered P) extra) r
  obtain ⟨n,D,hD⟩ := Specialization.exists_regular_chart (pack (payload W (numbered P) extra) L)
  let g := active D (payloadSystem d P.card b)
  let u := payloadPoles d P.card b ∘ source D
  have hu : u 0 = numbered P := poles_center D
  have hw : g 0 = setMark W L := active_center D
  have he : punctures u 0 = P := by rw [punctures,hu,numbered_image]
  have hg : OnProfile g u 0 := by
    constructor
    · rw [hu]; exact numbered_injective
    · rw [hw,frame_mark];exact hL
    · rw [hw,he,scalar_mark];exact hs
    · rw [hw,he]; exact hn
  exact ⟨L,n,D,hL,hD,hI,marked_chart hD hI (fun i => slot_regular D (.inl i))
    (fun i => slot_regular D (.inr (.inl i))) hg he x hx⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
