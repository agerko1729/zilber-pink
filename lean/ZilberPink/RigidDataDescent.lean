import ZilberPink.RigidDataMatched
import ZilberPink.RigidDataTuples

/-!
# Descent of every system from the isolated presentations
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

namespace RigidData
variable {q : ℕ} {w : ℤ}

/-- Only the numerator coefficients are required for the reverse direction. -/
theorem connection_of_numerators (V : Variation (AffineLine.model P) r)
    (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hx : x ∉ P) (ha : IsAlgebraic ℚ x)
    (hN : ∀ (d : Fin r → ℤ) (b : ℕ) s, s ∈ tuples P x V.weight d b q →
      ∀ i j k, IsAlgebraic ℚ ((matrixPart (basis (primary d P.card b q) s) i j).coeff k)) :
    ArithmeticConnection V := by
  let z : punctured P := ⟨x,hx⟩
  obtain ⟨d,G,Q,B,e,b,L,N,n,D,S,hS,H⟩ := exists_hodge_chart V z ha (0 : Vec q)
  letI := hS
  obtain ⟨y,hP,hi,⟨T,hT⟩,hdet,hm⟩ := H.isolated_with_returns hp ha
  unfold IsolatedPolarized at hi
  dsimp only at hi
  rw [hP] at hi
  have hy : Eligible P x V.weight d b q y := ⟨hP,hi.1,hi.2.1,hi.2.2.2,T,V.label,form V z,hT⟩
  have hs : base _ _ y ∈ tuples P x V.weight d b q := ⟨y,hy,rfl⟩
  exact arithmetic_of_matches H.generates hm hdet hi.2.1.fitted.logarithmicEnds
    (arithmetic_of_numerator hi.2.2.2 (hN d b _ hs))

theorem entries_iff (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hx : x ∉ P) (ha : IsAlgebraic ℚ x) :
    (∀ V : Variation (AffineLine.model P) r, V.weight = w → ArithmeticConnection V) ↔
      ∀ a ∈ entries P x w r q, IsAlgebraic ℚ a := by
  refine ⟨algebraic_entries hp,fun h V hw => ?_⟩
  rw [← hw] at h
  exact connection_of_numerators V hp hx ha (fun d b s hs =>
    numerator_algebraic (primary d P.card b q) (fun i => h _ (mem_entries hs i)))

def numerators (P : Finset ℂ) (x : ℂ) (w : ℤ) (r q : ℕ) : Set ℂ :=
  ⋃ (d : Fin r → ℤ) (b : ℕ) (i : Fin r) (j : Fin r) (k : ℕ),
    (fun s => (matrixPart (basis (primary d P.card b q) s) i j).coeff k) '' tuples P x w d b q

theorem countable_numerators : (numerators P x w r q).Countable :=
  countable_iUnion fun _ => countable_iUnion fun _ => countable_iUnion fun _ =>
    countable_iUnion fun _ => countable_iUnion fun _ => countable_tuples.image _

theorem numerators_iff (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hx : x ∉ P) (ha : IsAlgebraic ℚ x) :
    (∀ V : Variation (AffineLine.model P) r, V.weight = w → ArithmeticConnection V) ↔
      ∀ a ∈ numerators P x w r q, IsAlgebraic ℚ a := by
  constructor
  · intro h u hu
    simp only [numerators,mem_iUnion,mem_image] at hu
    obtain ⟨d,b,i,j,k,s,hs,rfl⟩ := hu
    exact numerator_algebraic _ (fun t => algebraic_entries hp h _ (mem_entries hs t)) i j k
  intro h V hw
  rw [← hw] at h
  apply connection_of_numerators (q:=q) V hp hx ha
  intro d b s hs i j k
  apply h
  simp only [numerators,mem_iUnion,mem_image]
  exact ⟨d,b,i,j,k,s,hs,rfl⟩

end RigidData

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
