import ZilberPink.HodgePatchesCarry

/-!
# Integral returns recover the entire projected level through the center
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

theorem HodgeChart.return_level : ∀ᶠ t in 𝓝 0, H.returnsIntegral t → H.loops t = H.loops 0 := by
  let F := family C W v x.val N
  have hL (t : Vec n) : F.L t * N = framePart (active C (basis W) t) := by
    change framePart (active C (basis W) t) * N⁻¹ * N = _
    rw [mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr H.mark),mul_one]
  filter_upwards [H.nearby,H.regular_family,H.integral_match S (Set.toFinite _)] with t ht hr hm hi
  have he := hm ht.2.1 hi
  funext γ
  have ha : ∀ u, AnalyticAt ℂ (H.equation t) (γ.val u).val := by
    obtain ⟨y,m,_,_,hp⟩ := ht.2.1
    intro u
    rw [← hp _ γ.property u]
    exact hr.fibers.self_of_nhds.1 _ (m γ.val u).property
  change returnMatrix (H.equation t) γ.val (framePart (active C (basis W) t)) = returns S (active C (basis W)) 0 γ
  rw [← hL,H.level.1,returnMatrix_mul ha _ _ H.mark,he γ.val γ.property]

def IntegralAt (W : Slots d l → Ring h) (v : Vec h → Fin l → ℂ) (z : ℂ) (y : Vec (h+r*r)) :=
  IntegralSystem (punctures v (base h r y)) (GaugeFamily.coeff W (base h r y)) z (FrameTuple.matrix h r y)

theorem HodgeChart.returnsIntegral_iff {y : Vec (h+r*r)} (ht : C.g t = changeMark N y) :
    H.returnsIntegral t ↔ IntegralAt W v x.val y := by
  have h₀ : source C t = base _ _ y := (congrArg (base _ _) ht).trans (preserves_base _ _)
  have hD : H.deleted t = punctures v (base _ _ y) := by
    simp only [HodgeChart.deleted,punctures,Function.comp_apply,h₀]
  have hA : H.equation t = GaugeFamily.coeff W (base _ _ y) := by
    funext z
    change system d l (basis W (source C t),z) = _
    rw [h₀];rfl
  have hL : (family C W v x.val N).L t = FrameTuple.matrix _ _ y := by
    change FrameTuple.matrix _ _ (C.g t)*N⁻¹ = _
    rw [ht,changeMark,matrix_pack,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr H.mark),mul_one]
  rw [HodgeChart.returnsIntegral,IntegralAt,hD,hA,hL]

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
