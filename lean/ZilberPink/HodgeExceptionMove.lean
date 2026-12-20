import ZilberPink.HodgeExceptionPacket
import ZilberPink.HodgeExceptionTransport

/-!
# Moving the deleted points and the auxiliary tuple on a full projected level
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

variable {k : ℕ}

def moves (V : Variation (AffineLine.model P) r) (x : punctured P) (S : Set (Path x x))
    (u : Vec q) (s : Fin P.card → Fin q) :=
  ∀ᶠ y in 𝓝 u, y ∈ parameterClosure u → Carries V x S (Finset.univ.image (y ∘ s))

include H in
theorem moves_of_rank (A : Specialization.Chart u k) (h : k ≤ H.rank (aux d P.card b q))
    (s : Fin P.card → Fin q) (hs : u ∘ s = numbered P) : moves V x S u s := by
  let f := aux d P.card b q
  have he : f (source D 0) = u := aux_center D
  have hA : Specialization.Chart (f (source D 0)) k := he.symm ▸ A
  obtain ⟨J,hj,h₀,hh⟩ := H.full_projection hA (aux_regular D) h
  rw [he] at hj h₀ hh
  have ht := hj.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [hh,ht.eventually H.carries,ht.eventually (deleted_eq H s hs)] with y hh hv hp hy
  obtain ⟨hl,_,he⟩ := hh hy
  have h := hv hl
  change H.deleted (J y) = Finset.univ.image (f (source D (J y)) ∘ s) at hp
  rw [hp,he] at h
  exact h

theorem moves_on_curve (V : Variation (AffineLine.model P) r) (x : punctured P) (hx : IsAlgebraic ℚ x.val)
    (A : Specialization.Chart u k) (hk : k ≤ 1) (hu : u ∉ isolatedTuples q)
    (s : Fin P.card → Fin q) (hs : u ∘ s = numbered P) :
    ∃ S : Set (Path x x), S.Finite ∧ Generates S ∧ moves V x S u s := by
  obtain ⟨d,Y,Z,T,e,b,L,N,n,D,S,hS,H⟩ := exists_hodge_chart V x hx u
  letI := hS
  exact ⟨S,Set.toFinite _,H.generates,moves_of_rank H A (hk.trans (rank_pos H hx hu)) s hs⟩

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
