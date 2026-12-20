import ZilberPink.LowFamilyRelations
import ZilberPink.HodgePatchesCenters

/-!
# Marked presentations of deficient projected rank have small images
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

open ProjectionPatches
variable {f : Vec h → Vec q} {j : ℕ}

def lowCenters (W : Slots d l → Ring h) (Q B : FamilyMatrix h r) (v : Vec h → Fin l → ℂ)
    (e : ℕ) (z : ℂ) (f : Vec h → Vec q) (j : ℕ) : Set (Vec (h+r*r)) :=
  {y | ∃ (P : Finset ℂ) (x : punctured P) (V : Variation (AffineLine.model P) r)
    (p : Vec (h+r*r)) (n : ℕ) (C : Specialization.Chart p n) (N : Mat r)
    (S : Set (Path x x)) (_ : Fintype S) (H : HodgeChart C W Q B v e V x N S),
      x.val = z ∧ unmark N p = y ∧ (∀ i, RegularOverAlgebraics C.g (fun t => f (source C t) i)) ∧ H.rank f < j}

theorem lowCenters_integral (hy : y ∈ lowCenters W Q B v e z f j) : IntegralAt W v z y := by
  obtain ⟨P,x,V,p,n,C,N,S,hS,H,rfl,rfl,_,_⟩ := hy
  letI := hS
  exact H.integral_center

/-- The exceptional image is taken simultaneously over all
markings, integral variations and choices of test loops. -/
theorem small_lowCenters (hz : IsAlgebraic ℚ z) :
    LowerDimension.Small j ((f ∘ base h r) '' lowCenters W Q B v e z f j) := by
  apply small_of_specialization
  rintro y ⟨P,x,V,p,n,C,N,S,hS,H,rfl,rfl,hf,hr⟩
  letI := hS
  obtain ⟨J,hJ,hI⟩ := H.integral_recover hz
  obtain ⟨k,s,b,hk,hb,h₀,_,he⟩ := H.exists_patch hf
  let F := f ∘ source C
  let g := F ∘ b
  let U := {z | AnalyticAt ℂ g z}
  have ha : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => (hf i).analyticAt C.analytic
  have hg : AnalyticAt ℂ g (select s (F 0)) := ha.comp_of_eq hb h₀
  have hh := ((select s).continuous.continuousAt.comp ha.continuousAt).eventually hg.eventually_analyticAt
  refine ⟨g '' U,LowerDimension.Small.image (hk.trans_lt hr) (fun _ h => h),?_⟩
  filter_upwards [hI,hJ.eventually he,hJ.eventually hh] with y hI he hh hy hs
  obtain ⟨hl,hb⟩ := hI hs (lowCenters_integral hy)
  exact ⟨_,hh,(he hl).trans (congrArg f hb)⟩

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
