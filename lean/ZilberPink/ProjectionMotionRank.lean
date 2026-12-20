import ZilberPink.ProjectionMotionFrame
import ZilberPink.ProjectionMotionDimension
import ZilberPink.HodgePatchesProject

/-!
# Character alignment bounds every arithmetic projection rank from below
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

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

open ConstantRank

include H in
theorem HodgeChart.rank_of_aligns {k i : ℕ} (ρ : Fin l → Fin h) (hv : v = fun y => y ∘ ρ)
    (π : Fin q → Fin h) (σ : Fin i → Fin q) (A : Specialization.Chart (base h r p ∘ π ∘ σ) k)
    (hf : ∀ i, RegularOverAlgebraics C.g (fun t => source C t (π i)))
    (hx : IsAlgebraic ℚ x.val) (hm : MotionAligns V x) :
    k ≤ H.rank (fun y => y ∘ π) := by
  subst v
  let f := fun y : Vec h => y ∘ π
  obtain ⟨j,τ,b,hr,hb,h₀,_,he⟩ := H.exists_patch (f:=f) hf
  obtain ⟨J,hJ,hrec⟩ := (H.recover_integral_near hx).self_of_nhds H.level
  rw [C.center] at hJ hrec
  have hc : source C 0 = base h r p := congrArg (base h r) C.center
  let z := unmark N p
  let ι := Fin.castAdd (r*r) ∘ π
  have hz : z ∘ ι = base h r p ∘ π := congrArg f (base_unmark N p)
  let F := f ∘ source C ∘ b
  have hF : AnalyticAt ℂ F (z ∘ ι ∘ τ) := by
    have ha : AnalyticAt ℂ (f ∘ source C) 0 := ((select π).analyticAt _).comp ((analytic_base h r _).comp C.analytic)
    have h := ha.comp_of_eq hb h₀
    change AnalyticAt ℂ F ((f (source C 0)) ∘ τ) at h
    rw [hc] at h
    rwa [← Function.comp_assoc,hz]
  have h₁ : z ∘ ι ∘ σ = base h r p ∘ π ∘ σ := congrArg (select σ) hz
  have hh : ∀ᶠ y in 𝓝 z, Specialization.Specializes z y → F (y ∘ ι ∘ τ) = y ∘ ι := by
    filter_upwards [ScottMotion.specialized_frame H.based hm (hrec.and (hJ.eventually he))] with y hy hs
    obtain ⟨t,⟨ht,hb⟩,hty,hi⟩ := hy hs
    have hu : Specialization.Specializes (source C 0) (base h r t) := by
      rw [hc,hty,← base_unmark N p];exact specializes_base hs
    obtain ⟨hl,hz⟩ := ht hu hi
    have hg := hb hl
    change F (f (source C (J t)) ∘ τ) = f (source C (J t)) at hg
    rw [hz,hty] at hg
    exact hg
  exact (dimension_of_specialized_projection ι σ τ (h₁.symm ▸ A) hF hh).trans_eq hr

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
