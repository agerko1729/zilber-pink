import ZilberPink.IntegralCentersMarked

/-!
# Separation of the pole coordinates in an auxiliary parameter family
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

theorem separated_poles_on_marked (hi : AlgebraicIsolatedPoles) (h₃ : ThreePointConnections)
    (U : Variation (AffineLine.model P) r) (hx : IsAlgebraic ℚ x.val)
    (hr : R.Finite) (hg : Generates R) (ho : IsOpen O) (hu : u ∈ O) (hs : deleted s u = P) :
    ∃ᶠ w in 𝓝 u, w ∈ markedLocus U x R s u O ∧ Separation.SeparatedOn (parameterClosure (u ∘ s)) (w ∘ s) := by
  obtain ⟨d,Y,Z,T,e,b,L,N,n,D,S,hS,H⟩ := exists_hodge_chart U x hx u
  letI := hS
  let f := aux d P.card b q ∘ source D
  have hf : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun i => (aux_regular D i).analyticAt D.analytic
  have he : f 0 = u := aux_center D
  have ht : Tendsto f (𝓝 0) (𝓝 u) := he ▸ hf.continuousAt.tendsto
  let g := fun y => aux d P.card b q y ∘ s
  have hl := approach_separated H hi h₃ (f:=g) (fun i => aux_regular D (s i)) hx hr hg
  intro hn
  obtain ⟨t,⟨hl,_,hy,_⟩,hm,h⟩ := (hl.and_eventually ((level_marked H hr hg ho hu hs).and (ht.eventually hn))).exists
  change Separation.SeparatedOn (parameterClosure (f 0 ∘ s)) (f t ∘ s) at hy
  rw [he] at hy
  exact h ⟨(hm hl).1,hy⟩


end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
