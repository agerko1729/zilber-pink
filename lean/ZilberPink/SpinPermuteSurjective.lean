import ZilberPink.SpinPermuteMeet
import ZilberPink.QuadraticSliceAll
import ZilberPink.ArithmeticDensity

/-! A regular parametrization of a loop-surjective arithmetic line with arithmetic deleted parameters. -/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Function Filter Module
open scoped Topology
noncomputable section

variable {d n : ℕ} {p : PrimeChart.Pol d}

open PathCover PathCover.QuadraticSlice

variable (hp : p ≠ 0) (ha : PrimeChart.ArithmeticProjection.Algebraic p)

include ha in
theorem exists_surjective_line {Y : Subvariety (obj p hp).X} (hd : sdim Y + 1 = d)
    {D : Set (obj p hp).X} (hD : IsClosed D) (hY : ¬ (Y : Set (obj p hp).X) ⊆ D)
    {E : Set (obj p hp).X} (hE : IsClosed E) (hn : E ≠ univ) :
    ∃ (P : Finset ℂ) (f : AffineLine.Space P → (obj p hp).X)
      (hf : (AffineLine.model P).RegularInCharts (obj p hp).M f) (b u : AffineLine.Space P),
      (∀ t ∈ P, IsAlgebraic ℚ t) ∧
      (∀ t, IsAlgebraic ℚ (AffineLine.coord t) → (obj p hp).M.AlgebraicPoint (f t)) ∧
      (∀ t, Surjective (FundamentalGroup.map hf.onPoints t)) ∧
      f b ∉ E ∧ f u ∈ (Y : Set (obj p hp).X) \ D := by
  cases d with
  | zero =>
    change ((Order.height Y).toNat:ℤ) + 1 = 0 at hd
    omega
  | succ d =>
    obtain ⟨L,s,t,w,z,hL,hs,ht,hw,hz⟩ := PathCover.SpinSlice.slice_meeting hp hd hD hY hE hn
    have ho : IsOpen {u : Vec 1 | u 0 ∈ punctured L.P} := (isOpen_punctured L.P).preimage (continuous_apply (0 : Fin 1))
    obtain ⟨u,hu,hu',_⟩ := mem_closure_iff_nhds.mp
      (Specialization.algebraic_dense (fun _ : Fin 1 => L.w.val)) _
      (ho.mem_nhds (show (fun _ : Fin 1 => L.w.val) ∈ {u : Vec 1 | u 0 ∈ punctured L.P} from L.w.property))
    let a : punctured L.P := ⟨u 0,hu⟩
    let q : region p := L.inc a
    let A := L.velocity
    have hA (i) : IsAlgebraic ℚ (A i) := hL.2.1 i
    have hq (i) : IsAlgebraic ℚ (q.val i) := by
      rw [show q.val = L.offset + a.val • A from L.formula a]
      exact (hL.1 i).add ((hu' 0).mul (hA i))
    have hl := (loops_near L a).self_of_nhds 1 one_ne_zero
    rw [one_pow,one_smul,one_smul] at hl
    have hq' (c : ℂ) : q.val + (c-a.val) • A = L.vector c := by
      rw [show q.val = L.offset + a.val • A from L.formula a,add_assoc,←add_smul,add_sub_cancel]
      rfl
    let P := poles q A 0
    let f := mapPlane q A 0
    have hh (s : ℂ) (v : region p) (hv : q.val + s • A = v.val) :
        ∃ b : AffineLine.Space P, f b = into p v := by
      have hv' : vector q A 0 s = v.val := by simpa [vector] using hv
      have hs := (valid q A 0 s).mpr (hv'.symm ▸ v.property)
      refine ⟨AffineLine.of s hs,congrArg (into p) (Subtype.ext ?_)⟩
      change vector q A 0 (AffineLine.coord (AffineLine.of s hs)) = _
      rwa [AffineLine.coord_of]
    obtain ⟨b,hb⟩ := hh (s-a.val) (back p w) ((hq' s).trans hs)
    obtain ⟨u,hu⟩ := hh (t-a.val) (back p z) ((hq' t).trans ht)
    refine ⟨P,f,PathCover.QuadraticSlice.regular q A 0,b,u,
      algebraic_poles q A 0 ℚ ha hq hA (fun _ => isAlgebraic_zero),?_,loops_of_inc q A 0 hp hl,
      by rwa [hb,into_back],by rwa [hu,into_back]⟩
    intro s hs
    apply (model p).algebraicPoint_of_chart (nonzero p _)
    rw [show f s = into p (inc q A 0 (AffineLine.planePoint s)) from rfl,chart_into]
    refine Fin.cases isAlgebraic_one fun i => ?_
    change IsAlgebraic ℚ (vector q A 0 (AffineLine.coord s) i)
    simpa [vector] using (hq i).add (hs.mul (hA i))

end
end ZilberPink.Coordinates.AffinePrincipal
