import ZilberPink.IntegralCentersPoles
import ZilberPink.HodgePatchesLocus

/-!
# Approaching isolated puncture sets with one fixed presentation and marking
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

theorem isolated_mem (hx : IsAlgebraic ℚ x.val)
    (hi : IsolatedPolarized (primary d P.card b q) (polesOf d P.card b q) x.val (unmark N (D.g t))) :
    H.deleted t ∈ isolatedConfigurations := by
  let o : k₀ := ⟨x.val,mem_algebraicClosure_iff.mpr hx⟩
  refine mem_iUnion_of_mem r (mem_iUnion_of_mem d (mem_iUnion_of_mem P.card
    (mem_iUnion_of_mem b (mem_iUnion_of_mem q (mem_iUnion_of_mem o ⟨_,hi,?_⟩)))))
  simp only [Function.comp_apply,base_unmark]
  rfl

theorem approach_isolated_configurations (hx : IsAlgebraic ℚ x.val) :
    ∃ᶠ t in 𝓝 0, BettiLevel S D (primary d P.card b q) (universalQ d P.card b q) e V N t ∧
      H.deleted t ∈ isolatedConfigurations :=
  (H.approach_isolated_polarized hx).mono fun _ h => ⟨h.1,isolated_mem H hx h.2⟩

theorem level_marked (hr : R.Finite) (hg : Generates R) (ho : IsOpen O) (hu : u ∈ O) (hs : deleted s u = P) :
    ∀ᶠ t in 𝓝 0, BettiLevel S D (primary d P.card b q) (universalQ d P.card b q) e V N t →
      let w := aux d P.card b q (source D t)
      w ∈ markedLocus V x R s u O ∧ deleted s w = H.deleted t := by
  have he : u ∈ parameterClosure u := fun _ _ h => h
  filter_upwards [parameter_near H ho hu he hs,H.carries_equation R hr hg] with t ht he hl
  exact ⟨⟨ht.1,ht.2.1,ht.2.2.symm ▸ (he hl).carries⟩,ht.2.2⟩

include H in
theorem isolated_on_marked (hx : IsAlgebraic ℚ x.val) (hr : R.Finite) (hg : Generates R)
    (ho : IsOpen O) (hu : u ∈ O) (hs : deleted s u = P) :
    ∃ᶠ w in 𝓝 u, w ∈ markedLocus V x R s u O ∧ deleted s w ∈ isolatedConfigurations := by
  let f := aux d P.card b q ∘ source D
  have hf : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun i => (aux_regular D i).analyticAt D.analytic
  have he : f 0 = u := aux_center D
  have ht : Tendsto f (𝓝 0) (𝓝 u) := he ▸ hf.continuousAt.tendsto
  intro hn
  obtain ⟨t,⟨hl,hi⟩,hm,h⟩ := ((approach_isolated_configurations H hx).and_eventually
    ((level_marked H hr hg ho hu hs).and (ht.eventually hn))).exists
  exact h ⟨(hm hl).1,(hm hl).2.symm ▸ hi⟩


end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
