import ZilberPink.RigidDataPuncture
import ZilberPink.RigidDataAll

/-!
# Arithmeticity of isolated deleted points implies three-point arithmeticity
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

namespace RigidData
variable {w : ℤ} {b q : ℕ} {s : Vec (size d l b q+r*r)}

theorem algebraic_base_of_insert (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hx : IsAlgebraic ℚ x)
    (hi : IsolatedPolarized (primary d l b q) (polesOf d l b q) x s)
    (he : punctures (polesOf d l b q) (base _ _ s) = P)
    (ha : ∀ z ∉ insert x P, insert z P ∈ isolatedConfigurations → IsAlgebraic ℚ z)
    (i : Fin (size d l b q)) : IsAlgebraic ℚ (base _ _ s i) := by
  obtain ⟨n,hn,hu⟩ := exists_puncture (firstPole d l b q) hi he hp hx (MvPolynomial.X i)
  have hh := ha _ hn hu
  have he' : Specialization.value (base _ _ s) (MvPolynomial.X i) = base _ _ s i :=
    MvPolynomial.eval₂_X ..
  rw [he'] at hh
  have hk : IsAlgebraic ℚ (n:ℂ) := mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).natCast_mem n)
  simpa only [add_sub_cancel_right] using hh.sub hk

theorem entries_of_insert (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hx : IsAlgebraic ℚ x)
    (ha : ∀ z ∉ insert x P, insert z P ∈ isolatedConfigurations → IsAlgebraic ℚ z) :
    ∀ a ∈ entries P x w r q, IsAlgebraic ℚ a := by
  intro a h
  simp only [entries,mem_iUnion,mem_image,tuples] at h
  obtain ⟨d,b,i,_,⟨s,hs,rfl⟩,rfl⟩ := h
  obtain ⟨he,hi,hn,hd,B,a,Q,hV⟩ := hs
  apply algebraic_base_of_insert hp hx _ he ha i
  unfold IsolatedPolarized
  dsimp only
  rw [he]
  exact ⟨hi,hn,⟨B,w,a,Q,hV⟩,hd⟩

/-- Only configurations with the prescribed points zero and one and a
single additional finite puncture are needed. The extra puncture can
be an ordinary point that has been deleted. -/
theorem threePointConnections_of_four_points
    (h : ∀ z ∉ ({-1,0,1} : Finset ℂ), {z,0,1} ∈ isolatedConfigurations → IsAlgebraic ℚ z) :
    ThreePointConnections := by
  apply threePointConnections_iff_entries.mpr
  intro a ha
  obtain ⟨r,hr⟩ := mem_iUnion.mp ha
  exact entries_of_insert AffineLine.algebraic_zero_one isAlgebraic_one.neg h a hr

end RigidData

theorem AlgebraicIsolatedPoles.threePointConnections (h : AlgebraicIsolatedPoles) :
    ThreePointConnections :=
  RigidData.threePointConnections_of_four_points fun z _ hz => h _ hz z (Finset.mem_insert_self ..)

theorem RigidData.allEntries_iff_poles :
    (∀ a ∈ allEntries, IsAlgebraic ℚ a) ↔ AlgebraicIsolatedPoles :=
  allEntries_iff.trans ⟨And.left,fun h => ⟨h,h.threePointConnections⟩⟩

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
