import ZilberPink.SpinSliceChord
import ZilberPink.ArithmeticDensity

/-! A regular parametrization of the chord with arithmetic deleted parameters. -/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Function Filter Module
open scoped Topology
noncomputable section

variable {d n : ℕ} {p : PrimeChart.Pol d}

open PathCover.QuadraticSlice

variable (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)

include ha in
theorem exists_algebraic_line {Y : Subvariety (obj p hp).X} (hd : sdim Y + 1 = d)
    {D : Set (obj p hp).X} (hD : IsClosed D) (hY : ¬ (Y : Set (obj p hp).X) ⊆ D)
    {E : (obj p hp).X → Set (obj p hp).X} (hE : ∀ x, IsClosed (E x)) (hn : ∀ x, E x ≠ univ) :
    ∃ (P : Finset ℂ) (f : AffineLine.Space P → (obj p hp).X)
      (_ : (AffineLine.model P).RegularInCharts (obj p hp).M f) (a b u : AffineLine.Space P),
      (∀ t ∈ P, IsAlgebraic ℚ t) ∧
      (∀ t, IsAlgebraic ℚ (AffineLine.coord t) → (obj p hp).M.AlgebraicPoint (f t)) ∧
      f b ∉ E (f a) ∧ f u ∈ (Y : Set (obj p hp).X) \ D := by
  obtain ⟨q,w,hq,hw,he,t,z,hz,ht⟩ := exists_algebraic_chord hp hd hD hY hE hn
  let A := w.val - q.val
  have hA (i) : IsAlgebraic ℚ (A i) := (hw i).sub (hq i)
  let P := poles q A 0
  let f := mapPlane q A 0
  have hh (s : ℂ) (v : region p) (hv : q.val + s • A = v.val) :
      ∃ b : AffineLine.Space P, f b = into p v := by
    have hv' : vector q A 0 s = v.val := by simpa [vector] using hv
    have hs := (valid q A 0 s).mpr (hv'.symm ▸ v.property)
    refine ⟨AffineLine.of s hs,congrArg (into p) (Subtype.ext ?_)⟩
    change vector q A 0 (AffineLine.coord (AffineLine.of s hs)) = _
    rwa [AffineLine.coord_of]
  obtain ⟨a,ha'⟩ := hh 0 q (by simp)
  obtain ⟨b,hb⟩ := hh 1 w (by simp [A])
  obtain ⟨u,hu⟩ := hh t (back p z) ht
  refine ⟨P,f,PathCover.QuadraticSlice.regular q A 0,a,b,u,
    algebraic_poles q A 0 ℚ ha hq hA (fun _ => isAlgebraic_zero),?_,by rwa [hb,ha'],by rwa [hu,into_back]⟩
  intro s hs
  apply (model p).algebraicPoint_of_chart (nonzero p _)
  rw [show f s = into p (inc q A 0 (AffineLine.planePoint s)) from rfl,chart_into]
  refine Fin.cases isAlgebraic_one fun i => ?_
  change IsAlgebraic ℚ (vector q A 0 (AffineLine.coord s) i)
  simpa [vector] using (hq i).add (hs.mul (hA i))

end
end ZilberPink.Coordinates.AffinePrincipal
