import ZilberPink.PunctureMarksAdjusted
import ZilberPink.MovingPuncturesArithmetic

/-!
# Recovering the original integral framing of an arithmetic Hodge chart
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

open GaugeFamily

structure BasedPresentation (W : Slots d l → Ring h) (v : Vec h → Fin l → ℂ)
    (V : Variation (AffineLine.model P) r) (x : punctured P) (y : Vec (h+r*r)) : Prop where
  poles : punctures v (base h r y) = P
  distinct : Injective (v (base h r y))
  denominator : scalarPart (basis W (base h r y)) = polePolynomial P
  normal : NormalSplit P (coeff W (base h r y)) d
  realized : ∃ R : Realization V (coeff W (base h r y)), ConjugateReturn.initial x R = FrameTuple.matrix h r y

include H in
theorem HodgeChart.based : BasedPresentation W v V x (unmark N p) := by
  have hc : source C 0 = base h r (unmark N p) := by rw [source,Function.comp_apply,C.center,base_unmark]
  have hD : punctures v (source C 0) = P := H.central
  have hL : (family C W v x.val N).L 0 = FrameTuple.matrix h r (unmark N p) := by
    change FrameTuple.matrix _ _ (C.g 0)*N⁻¹ = _
    rw [C.center,unmark,changeMark,matrix_pack]
  have he : (family C W v x.val N).coeff 0 = coeff W (source C 0) := rfl
  constructor <;> rw [← hc]
  · exact hD
  · exact H.nearby.self_of_nhds.1.distinct
  · exact H.nearby.self_of_nhds.1.denominator.trans (congrArg polePolynomial hD)
  · have hh : NormalSplit (punctures v (source C 0)) (coeff W (source C 0)) d := H.nearby.self_of_nhds.1.normal
    rwa [hD] at hh
  rw [← he,← hL]
  obtain ⟨R,hR,_⟩ := H.realized
  exact ⟨R,hR⟩

theorem BasedPresentation.adjustable_finite {y : Vec (h+r*r)} (hP : BasedPresentation W v V x y)
    (hx : IsAlgebraic ℚ x.val) (hm : (group V x : Set (RationalChange r)).Finite)
    (hv : ∀ σ : ArithmeticAut, punctures v (σ ∘ base h r y) = P.image σ) : Adjustable W v x.val y := by
  obtain ⟨R,he⟩ := hP.realized
  intro U hU
  filter_upwards [hU] with t ht hs
  obtain ⟨σ,rfl⟩ := hs
  exact ⟨_,ht,rfl,finite_integral_conjugates hv hP.denominator hP.normal.fitted.logarithmicEnds R he hm hx σ⟩


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
