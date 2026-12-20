import ZilberPink.MovingPuncturesIsolated
import ZilberPink.MovingPuncturesFinite

/-!
# Isolated coefficients with finite monodromy are algebraic even when the poles may move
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

open GaugeFamily ConjugateReturn
variable {b : Vec (h+r*r)}
    (hv : ∀ σ : ArithmeticAut, punctures v (σ ∘ base h r b) = P.image σ)
    (hd : scalarPart (basis W (base h r b)) = polePolynomial P)
    (ha : LogarithmicEnds P (coeff W (base h r b)))
    (R : Realization V (coeff W (base h r b)))
    (he : ConjugateReturn.initial x R = FrameTuple.matrix h r b)
    (hm : (group V x : Set (RationalChange r)).Finite)
    (hx : IsAlgebraic ℚ x.val)

include hv hd ha he hm hx in
theorem finite_integral_conjugates (σ : ArithmeticAut) : IntegralAt W v x.val (σ ∘ b) := by
  have hy : σ x.val ∉ P.image σ := fun hn => by
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hn
    exact x.property (σ.injective he ▸ hu)
  let y : punctured (P.image σ) := ⟨_,hy⟩
  have hi := integral_of_finite_moving R hm ha σ (y:=y) Finset.Subset.rfl rfl (analytic_coeff_act σ W _ hd)
  change IntegralSystem (punctures v (σ ∘ base h r b)) (coeff W (σ ∘ base h r b)) x.val
    (σ.toRingHom.mapMatrix (FrameTuple.matrix h r b))
  rw [hv,coeff_act,← he,← σ.fix hx]
  exact hi

include hv hd ha he hm hx in
/-- For the universal polynomial presentation use `punctures_act`
to identify the new punctures. The only arithmetic point required
as input is the ordinary marking. -/
theorem IsolatedData.algebraic_of_finite (hi : IsolatedData W v x.val b) :
    ∀ i, IsAlgebraic ℚ (base h r b i) := by
  apply hi.algebraic_of_conjugates
  intro U hU
  filter_upwards [hU] with t ht hs
  obtain ⟨σ,rfl⟩ := hs
  exact ⟨_,ht,rfl,finite_integral_conjugates hv hd ha R he hm hx σ⟩


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
