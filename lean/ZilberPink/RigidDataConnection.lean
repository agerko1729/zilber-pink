import ZilberPink.RigidDataGauge
import ZilberPink.IntegralCentersPoles

/-!
# Arithmeticity of all unmarked coordinates of an isolated system
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

theorem IsolatedData.algebraic_of_connection (hi : IsolatedData W v x y)
    (hx : x ∉ P) (hp : ∀ p ∈ P, IsAlgebraic ℚ p)
    (hv : ∀ u, Specialization.Specializes (base h r y) u → punctures v u = P)
    (hd : scalarPart (basis W (base h r y)) = polePolynomial P)
    (hn : NormalSplit P (coeff W (base h r y)) d)
    (ha : HasArithmeticEquation P (coeff W (base h r y))) :
    ∀ i, IsAlgebraic ℚ (base h r y i) := by
  have hh := hi.1.approx_of_gauge hx hp hv hd (split_gauge hd hn hx ha)
  obtain ⟨z,⟨hs,hz,ha⟩,he⟩ := (hh.and_eventually hi.2).exists
  rwa [he hs hz] at ha

theorem numerator_algebraic {s : Vec h} (W : Slots d l → Ring h) (ha : ∀ i, IsAlgebraic ℚ (s i))
    (i j : Fin r) (k : ℕ) : IsAlgebraic ℚ ((matrixPart (basis W s) i j).coeff k) := by
  rw [← matrix_basis]
  change IsAlgebraic ℚ (((matrixPart W i j).map (Specialization.value s)).coeff k)
  rw [Polynomial.coeff_map]
  exact Specialization.algebraic_value ha _

theorem arithmetic_of_numerator {s : Vec h} (hd : scalarPart (basis W s) = polePolynomial P)
    (ha : ∀ i j k, IsAlgebraic ℚ ((matrixPart (basis W s) i j).coeff k)) :
    ArithmeticRegular P (coeff W s) := by
  refine ⟨1,_,ha,fun z hz i j => ?_⟩
  rw [coeff,system,hd,eval_polePolynomial,pow_one,div_eq_inv_mul]
  rfl

theorem IsolatedData.connection_iff (hi : IsolatedData W v x y)
    (hx : x ∉ P) (hp : ∀ p ∈ P, IsAlgebraic ℚ p)
    (hv : ∀ u, Specialization.Specializes (base h r y) u → punctures v u = P)
    (hd : scalarPart (basis W (base h r y)) = polePolynomial P)
    (hn : NormalSplit P (coeff W (base h r y)) d) {V : Variation (AffineLine.model P) r}
    (R : Realization V (coeff W (base h r y))) :
    ArithmeticConnection V ↔ ∀ i, IsAlgebraic ℚ (base h r y i) :=
  ⟨fun ha => hi.algebraic_of_connection hx hp hv hd hn ⟨V,⟨R⟩,ha⟩,
    fun ha => ⟨_,arithmetic_of_numerator hd (numerator_algebraic W ha),hn.fitted.logarithmicEnds,⟨R⟩⟩⟩

variable {b q : ℕ} {s t : Vec (size d l b q)}

theorem fixed_polesOf (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hs : punctures (polesOf d l b q) s = P)
    (ht : Specialization.Specializes s t) : punctures (polesOf d l b q) t = P := by
  have he : polesOf d l b q t = polesOf d l b q s := by
    funext i
    have hx : polesOf d l b q s i ∈ P := hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact specializes_fixed_entry ht _ (hp _ hx)
  unfold punctures at hs ⊢
  rwa [he]

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
