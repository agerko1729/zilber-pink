import ZilberPink.IntegralCentersPacket
import ZilberPink.HodgeCurveRank

/-!
# Positive projected rank unless the puncture set itself has an isolated presentation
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

theorem rank_positive_of_poles (hx : IsAlgebraic ℚ x.val) (hs : deleted s u = P)
    (hi : P ∉ isolatedConfigurations) : 1 ≤ H.rank (aux d P.card b q) := by
  by_contra! hn
  have hz : H.rank (aux d P.card b q) = 0 := by omega
  have he := (H.isolated_iff (aux_regular D)).mp hz
  have hh := parameter_near H isOpen_univ (mem_univ u) (show u ∈ parameterClosure u from fun _ _ h => h) hs
  obtain ⟨t,⟨hl,hp⟩,he,hh⟩ := ((approach_isolated_configurations H hx).and_eventually (he.and hh)).exists
  have ht := hh.2.2
  rw [he hl,aux_center D,hs] at ht
  exact hi (ht.symm ▸ hp)

theorem carries_of_curve (U : Variation (AffineLine.model P) r) (hx : IsAlgebraic ℚ x.val) (hr : R.Finite)
    (hg : Generates R) (hs : deleted s u = P) (hi : P ∉ isolatedConfigurations)
    {k : ℕ} (A : Specialization.Chart u k) (hk : k ≤ 1) :
    ∀ᶠ y in 𝓝 u, Specialization.Specializes u y → Carries U x R (deleted s y) := by
  obtain ⟨d,Y,Z,T,e,b,L,N,n,D,S,hS,H⟩ := exists_hodge_chart U x hx u
  letI := hS
  have hv : Transported U x R U x id :=
    ⟨rfl,rfl,rfl,rfl,by simpa only [image_id] using hg,fun _ _ => ⟨fun _ => rfl,rfl⟩⟩
  have h := marked_open_of_rank H A (hk.trans (rank_positive_of_poles H hx hs hi))
    isOpen_univ (mem_univ u) (show u ∈ parameterClosure u from fun _ _ h => h) hs hr hv
  exact h.mono fun _ ht he => (ht (mem_parameterClosure.mpr he)).2.2


end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
