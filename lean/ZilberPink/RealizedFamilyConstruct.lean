import ZilberPink.RealizedFamilyUnpack

/-!
# The filtered presentation chart with auxiliary parameters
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

/-- The unmarked coordinates contain the split coefficient system,
ordered poles, horizontal form, flag basis and auxiliary tuple. -/
def HasPresentationChart (V : Variation (AffineLine.model P) r) (x : punctured P) {k : ℕ} (y : Vec k) :=
  ∃ (d : Fin r → ℤ) (W : Space d P.card) (Q B : PolMat r) (e b : ℕ) (L N : Mat r) (n : ℕ)
    (D : Specialization.Chart (pack (allData W (numbered P) b Q B y) L) n)
    (S : Set (Path x x)) (_ : Fintype S),
    HodgeChart D (primary d P.card b k) (universalQ d P.card b k) (universalB d P.card b k)
      (polesOf d P.card b k) e V x N S

theorem construct_chart {k b : ℕ} {W : Space d P.card} {Q B : PolMat r} {L : Mat r} {y : Vec k}
    (R : Realization V (fun t => system d P.card (W,t)))
    (D : Specialization.Chart (pack (allData W (numbered P) b Q B y) L) n)
    (hf : FlatForm.Adapted R (evaluate B)) (hQ : Profile 0 b Q) (hB : Profile 0 b B)
    (hN : N.det ≠ 0) (hm : R.C (AffineLine.of x.val x.property) x.val * N = L)
    (hD : D.Regular) (hI : Saturated (markingSlots _ r) (pack (allData W (numbered P) b Q B y) L))
    (hret : ∀ γ : Path x x, returnMatrix (fun t => system d P.card (W,t)) γ L =
        N⁻¹ * V.loopMatrices (AffineLine.classicalLine P) x (.fromPath (.mk γ)) * N)
    (hg : L.transpose * overPoles P e Q x.val * L = N.transpose * FlatForm.Q V (AffineLine.of x.val x.property) * N)
    (h : LeafChart D (primary d P.card b k) (universalQ d P.card b k) (universalB d P.card b k)
        (polesOf d P.card b k) V.label V.weight e x) : HasPresentationChart V x y := by
  obtain ⟨S,hS,hG,ht⟩ := h
  letI := hS
  let O := primary d P.card b k
  let T := universalB d P.card b k
  let U := universalQ d P.card b k
  let v := polesOf d P.card b k
  obtain ⟨hp,hA,hk,hF,hL',hQ'⟩ := unpack_family (R := R) (x := x) D hQ hB hm hN
  have hh : HodgeChart D O U T v e V x N S :=
    hodgeChart_of_central (R := R) (L := L) (Z := Q) (T := B) (N := N) (x := x) (S := S) (e := e) (C := D) (W := O) (Q := U) (B := T) (v := v)
      hD hN hI (fun i => slot_regular D (.inr (.inl i))) hp hA hk hF hf hL' hQ' hret hg hG ht
  exact ⟨d,W,Q,B,e,b,L,N,n,D,S,hS,hh⟩

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
