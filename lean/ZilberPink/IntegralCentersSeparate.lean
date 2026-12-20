import ZilberPink.IntegralCentersPacket
import ZilberPink.ConjugateBelyiReduction

/-!
# Changing to separated parameters using isolated poles and three-point arithmeticity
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

variable (hi : AlgebraicIsolatedPoles) (h₃ : ThreePointConnections)

include hi h₃ in
theorem approach_separated {j : ℕ} {f : Vec (size d P.card b q) → Vec j}
    (hf : ∀ i, RegularOverAlgebraics D.g (fun t => f (source D t) i)) (hx : IsAlgebraic ℚ x.val) (hr : R.Finite) (hg : Generates R) :
    ∃ᶠ t in 𝓝 0, H.separatedPoint f t := by
  intro hn
  obtain ⟨t,⟨hl,hp⟩,hh,hs,hn⟩ := ((approach_isolated_configurations H hx).and_eventually
    ((H.carries_equation R hr hg).and
      ((H.separated_connection hx hf).and (eventually_eventually_nhds.mpr hn)))).exists
  obtain ⟨U,_,_,hU,_⟩ := hh hl
  exact hs hl (hi _ hp) ⟨U,hU,h₃.arithmetic (hi _ hp) U⟩ hn

include H hi h₃ in
theorem separated_on_marked (hx : IsAlgebraic ℚ x.val) (hr : R.Finite) (hg : Generates R)
    (ho : IsOpen O) (hu : u ∈ O) (hs : deleted s u = P) :
    ∃ᶠ w in 𝓝 u, w ∈ markedLocus V x R s u O ∧ Separation.SeparatedOn (parameterClosure u) w ∧
      ∃ σ : ArithmeticAut, σ ∘ u = w := by
  let f := aux d P.card b q ∘ source D
  have hf : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun i => (aux_regular D i).analyticAt D.analytic
  have he : f 0 = u := aux_center D
  have ht : Tendsto f (𝓝 0) (𝓝 u) := he ▸ hf.continuousAt.tendsto
  intro hn
  obtain ⟨t,⟨hl,_,hy,hσ⟩,hm,h⟩ := ((approach_separated H hi h₃ (aux_regular D) hx hr hg).and_eventually
    ((level_marked H hr hg ho hu hs).and (ht.eventually hn))).exists
  rw [aux_center D] at hy hσ
  exact h ⟨(hm hl).1,hy,hσ⟩


end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
