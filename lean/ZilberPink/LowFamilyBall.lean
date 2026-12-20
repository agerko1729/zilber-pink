import ZilberPink.HodgeCurveDimension
import ZilberPink.LowFamilyImages

/-!
# Open parameter charts closed under nearby arithmetic specialization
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


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open ConstantRank
variable {q k : ℕ} {f : Vec n → Vec q}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Vec n → Y}

namespace ProjectionPatches

variable {A K T : Set (Vec q)} {u y z : Vec q}

open FreeCoordinates
variable {j : ℕ}

/-- A complex coordinate patch which contains, as germs, all
specializations of each of its points over the algebraic numbers. -/
structure ParameterBall (k q : ℕ) where
  U : Set (Vec k)
  openU : IsOpen U
  convex : Convex ℝ U
  g : Vec k → Vec q
  G : Vec q → Vec k
  analytic : AnalyticOnNhd ℂ g U
  inverse : ∀ t ∈ U, G (g t) = t
  regular : ∀ t ∈ U, AnalyticAt ℂ G (g t)
  recovers : ∀ t ∈ U, ∀ᶠ y in 𝓝 (g t), y ∈ parameterClosure (g t) → g (G y) = y

variable (D : ParameterBall k q)

namespace ParameterBall

theorem small {S : Set (Vec q)} (h : LowerDimension.Small k S) :
    LowerDimension.Small k (D.U ∩ D.g ⁻¹' S) := by
  let T := {z | AnalyticAt ℂ D.G z}
  have hi : AnalyticOnNhd ℂ D.G T := fun _ h => h
  apply (h.map hi).subset
  rintro t ⟨ht,hs⟩
  exact ⟨D.g t,⟨hs,D.regular t ht⟩,D.inverse t ht⟩

theorem compares {t : Vec k} (ht : t ∈ D.U) (E : Specialization.Chart (D.g t) j) :
    j ≤ k ∧ (k ≤ j → ∀ᶠ z in 𝓝 t, D.g z ∈ parameterClosure (D.g t)) := by
  let F := D.G ∘ E.g
  let G := retract E ∘ D.g
  have hf : F 0 = t := (congrArg D.G E.center).trans (D.inverse t ht)
  have hg : G t = 0 := sub_self _
  have hF : AnalyticAt ℂ F 0 := (D.regular t ht).comp_of_eq E.analytic E.center
  have hG : AnalyticAt ℂ G t := (analytic_retract E _).comp (D.analytic t ht)
  have hh := E.analytic.continuousAt.tendsto
  rw [E.center] at hh
  have he : ∀ᶠ z in 𝓝 0, D.g (F z) = E.g z := by
    filter_upwards [hh.eventually (D.recovers t ht),E.lands] with z hh hz
    exact hh (mem_parameterClosure.mpr hz)
  have h := inverse_in_dimension hF hG hf (by
    filter_upwards [he,E.coords] with z he hz
    change retract E (D.g (F z)) = z
    rw [he,retract,hz,add_sub_cancel_left])
  refine ⟨h.1,fun hj => ?_⟩
  have h' := hG.continuousAt.tendsto
  rw [hg] at h'
  filter_upwards [h.2 hj,h'.eventually he,h'.eventually E.lands] with t ht hd he
  rw [ht] at hd
  rw [hd]
  exact mem_parameterClosure.mpr he

end ParameterBall

end ProjectionPatches

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
