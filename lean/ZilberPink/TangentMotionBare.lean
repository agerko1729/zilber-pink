import ZilberPink.TangentMotionEntries
import ZilberPink.TangentMotionOperator
import ZilberPink.TangentMotionComparison

/-!
# Removing the auxiliary coefficients and the Hodge and frame data from the tangent test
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

open ConstantRank Specialization

theorem polynomials_iff_solvable {z : Vec h} {k : ℕ} (D : Specialization.Chart z k)
    (π : Slots d l → Fin h) (hW : basis W = fun y => y ∘ π) :
    PolynomialVelocities P W D ↔ SolvableTangents P (basis W z) := by
  let F : Vec h →L[ℂ] Space d l := LinearMap.toContinuousLinearMap
    { toFun := fun y => y ∘ π, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he : fderiv ℂ (basis W ∘ D.g) 0 = F.comp (fderiv ℂ D.g 0) := by
    rw [show basis W = F from hW,fderiv_comp _ F.differentiableAt D.analytic.differentiableAt,F.fderiv]
  have hh := projected_relationTangent z (π ∘ slot d l)
  rw [← D.tangent_range] at hh
  have hc : coefficientTuple (basis W z) = z ∘ π ∘ slot d l := by rw [hW];rfl
  unfold PolynomialVelocities SolvableTangents
  dsimp only
  rw [he,hc,← hh]
  constructor
  · rintro h a ⟨u,⟨b,rfl⟩,ha⟩
    obtain ⟨Q,hQ,hb⟩ := h b
    have hv : coefficientTuple ((F.comp (fderiv ℂ D.g 0)) b) = coefficientTuple a := ha
    obtain ⟨hs,hm⟩ := parts_eq hv
    rw [velocity,hs,hm] at hb
    exact ⟨Q,hQ,hb⟩
  intro h b
  exact h _ ⟨_,⟨b,rfl⟩,rfl⟩

theorem HodgeChart.omissions_iff_operator [Fintype S] (H : HodgeChart C W Q B v e V x N S)
    (s : Fin l → Fin h) (hv : v = fun y => y ∘ s) (π : Slots d l → Fin h) (hW : basis W = fun y => y ∘ π)
    (hx : IsAlgebraic ℚ x.val) : OmitsDisks V x ↔ SolvableTangents P (basis W (source C 0)) := by
  obtain ⟨k,⟨D⟩⟩ := Specialization.exists_chart (source C 0)
  exact (H.omissions_iff_velocities D s hv hx).trans
    ((H.velocities_iff_operator D).trans (polynomials_iff_solvable D π hW))

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
