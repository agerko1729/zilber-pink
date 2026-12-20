import ZilberPink.ScottMotionData
import ZilberPink.ArithmeticOrbitDisk
import ZilberPink.MovingPuncturesArithmetic

/-!
# A disk alternative for ordinary traces with transported meridians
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

open AffineLine RiemannCover.Inertia Physical ScottMotion Energy.Characters LowerDimension

variable {k : ℕ} {s : Vec k} {G : Specialization.Chart s n}
    {A : Vec n → ℂ → Mat r} {u : Vec n → Vec l} {L : Vec n → Mat r}
    {R : Realization V (A 0)} {hn : NormalSplit P (A 0) d}

def movingValues {B : ℂ → Mat r} (R : Realization V B) (hn : NormalSplit P B d)
    (γ : Path x x) : Set ℂ :=
  {z | ∃ (σ : ArithmeticAut) (y : punctured (P.image σ)) (e : Change ⟨P,x⟩ ⟨P.image σ,y⟩),
    σ x.val = y.val ∧ MeridianOrbit.Slide e ∧ (∀ t ∈ P, e.map t = σ t) ∧
      (moved R hn σ e (.fromPath (.mk γ))).trace = z}

def FillsDisk (K : Set ℂ) (a : ℂ) : Prop :=
  ∃ U ∈ 𝓝 a, (U \ K).Countable

theorem return_disk (H : ChartData (A:=A) G R x L u) (hn : NormalSplit P (A 0) d) (γ : Path x x) :
    (∀ᶠ t in 𝓝 0, (returnMatrix (A t) γ (L t)).trace = (returnMatrix (A 0) γ (L 0)).trace) ∨
      FillsDisk (movingValues R hn γ) (V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace := by
  rw [← H.central γ]
  have ha : AnalyticAt ℂ (fun t => (returnMatrix (A t) γ (L t)).trace) 0 :=
    ((traceLinearMap (Fin r) ℂ ℂ).toContinuousLinearMap.analyticAt _).comp (H.analytic_return γ)
  apply orbit_fills_disk G ha
  filter_upwards [H.slides hn {γ} (finite_singleton _)] with t ht he
  obtain ⟨σ,hσ⟩ := he
  obtain ⟨y,e,hy,hs,hm,hh⟩ := ht σ hσ
  exact ⟨σ,y,e,hy,hs,hm,congrArg trace (hh γ (mem_singleton _)).symm⟩


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
