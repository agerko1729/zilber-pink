import ZilberPink.InfinitesimalChartLeaves

/-!
# Regular charts with auxiliary coordinates and ordered punctures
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


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

/-- Any extra coefficients (for instance flag data) can be retained as
coordinates. No statement about their Hodge-theoretic meaning is implied. -/
abbrev Packet (d : Fin r → ℤ) (l b : ℕ) := Slots d l ⊕ Fin l ⊕ Fin b

variable {b : ℕ}

def assemblePacket (w : Space d l) (v : Fin l → ℂ) (y : Vec b) :
    Vec (Fintype.card (Packet d l b)) :=
  Sum.elim w (Sum.elim v y) ∘ (Fintype.equivFin (Packet d l b)).symm

variable {w : Space d l} {v : Fin l → ℂ} {y : Vec b}
    (D : Specialization.Chart (assemblePacket w v y) n)

def readPacket (a : Vec n) (i : Packet d l b) := D.g a (Fintype.equivFin _ i)

theorem packet_center : readPacket D 0 = Sum.elim w (Sum.elim v y) := by
  funext i
  rw [readPacket,D.center,assemblePacket,Function.comp_apply,Equiv.symm_apply_apply]

theorem packet_regular (i : Packet d l b) :
    RegularOverAlgebraics D.g (fun t => readPacket D t i) := by
  simpa only [readPacket,MvPolynomial.eval₂_X] using
    RegularOverAlgebraics.polynomial (z := D.g) (MvPolynomial.X (Fintype.equivFin _ i))

def packetSystem (a : Vec n) : Space d l := readPacket D a ∘ Sum.inl

def packetPoles (a : Vec n) (i : Fin l) := readPacket D a (.inr (.inl i))

theorem packet_system : packetSystem D 0 = w := by rw [packetSystem,packet_center]; rfl

theorem packet_poles : packetPoles D 0 = v := by
  funext i
  rw [packetPoles,packet_center]; rfl

/-- Algebraic coordinates occur arbitrarily near the center of the ambient
chart. This assertion does not restrict the points to a monodromy fiber. -/
theorem packet_algebraic : ∃ᶠ t in 𝓝 0, ∀ i, IsAlgebraic ℚ (readPacket D t i) :=
  D.frequently_algebraic.mono fun _ h i => h (Fintype.equivFin _ i)

def numbering (P : Finset ℂ) : Fin P.card ≃ ↥P :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm

def numbered (P : Finset ℂ) (i : Fin P.card) := (numbering P i).val

theorem numbered_injective : Injective (numbered P) := Subtype.val_injective.comp (numbering P).injective

theorem numbered_image : Finset.univ.image (numbered P) = P := by
  ext t
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact (numbering P i).property
  intro ht
  obtain ⟨i,hi⟩ := (numbering P).surjective ⟨t,ht⟩
  exact ⟨i,congrArg Subtype.val hi⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
