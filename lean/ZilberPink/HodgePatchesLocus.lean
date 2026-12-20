import ZilberPink.HodgePatchesPoles
import ZilberPink.HodgePatchesEquation
import ZilberPink.HodgePatchesTransfer

/-!
# The locus of parameters carrying the marked integral system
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

variable {P' : Finset ℂ} {U : Variation (AffineLine.model P') r} {o : punctured P'}
    {R : Set (Path o o)} {g : Path o o → Path x x}
    {s : Fin l → Fin q} {w : Vec q} {O : Set (Vec q)}

/-- The tuple includes an ordered list of punctures, read using s.
The return test keeps the complex paths of one fixed set R. -/
def markedLocus (U : Variation (AffineLine.model P') r) (o : punctured P') (R : Set (Path o o))
    (s : Fin l → Fin q) (w : Vec q) (O : Set (Vec q)) :=
  {u ∈ O | u ∈ parameterClosure w ∧ Carries U o R (deleted s u)}

def descentOn (U : Variation (AffineLine.model P') r) (o : punctured P') (R : Set (Path o o))
    (s : Fin l → Fin q) (A : Set (Vec q)) :=
  ∀ u ∈ A, (∀ i, IsAlgebraic ℚ (u i)) → DescendsAt U o R (deleted s u)

include H in
theorem parameter_near (ho : IsOpen O) (hu : u ∈ O) (hd : u ∈ parameterClosure w) (hs : deleted s u = P) :
    ∀ᶠ t in 𝓝 0, let y := aux d P.card b q (source D t)
      y ∈ O ∧ y ∈ parameterClosure w ∧ deleted s y = H.deleted t := by
  let f := aux d P.card b q ∘ source D
  have hf : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun i => (aux_regular D i).analyticAt D.analytic
  have he : f 0 = u := aux_center D
  have hm := parameter_mem (f := f) (D.relations.of_regular (aux_regular D))
  rw [he] at hm
  have ht : Tendsto f (𝓝 0) (𝓝 u) := he ▸ hf.continuousAt.tendsto
  obtain ⟨z,hz⟩ := read_numbering s u hs
  have hp : deleted s u = deleted z u := by rw [hs,deleted,hz,numbered_image]
  filter_upwards [ht.eventually (ho.mem_nhds hu),hm,deleted_eq H z hz] with t ht hm he
  exact ⟨ht,fun p h he => hm p h (hd p h he),(specialize_deleted hp hm).trans he.symm⟩

theorem contributes_on (ho : IsOpen O) (hu : u ∈ O) (hw : u ∈ parameterClosure w)
    (hs : deleted s u = P) (hr : R.Finite) (hv : Transported U o R V x g)
    (hd : descentOn U o R s (markedLocus U o R s w O)) :
    H.contributes (aux d P.card b q) (markedLocus U o R s w O) := by
  filter_upwards [parameter_near H ho hu hw hs,H.carries_equation (g '' R) (hr.image _) hv.2.2.2.2.1]
    with t hp hc hl
  let y := aux d P.card b q (source D t)
  have he : deleted s y = H.deleted t := hp.2.2
  have ht := hv.carriesEquation (hc hl)
  have hy : y ∈ markedLocus U o R s w O := ⟨hp.1,hp.2.1,he.symm ▸ ht.carries⟩
  refine ⟨hy,fun ha => ?_⟩
  exact ⟨he ▸ algebraic_deleted s ha,ht.descends (he ▸ hd y hy ha)⟩

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
