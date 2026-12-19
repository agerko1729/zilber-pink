import ZilberPink.CharacterProjected
import ZilberPink.CharacterGradient
import ZilberPink.EnergyPathDegree
import ZilberPink.YGArea

/-!
# The fixed-precision criterion on the actual character covering
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Hermitian Cut Motion MeasureTheory
variable {B : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    {P : Finset ℂ} {q r : ℕ} (D : Family B q) {π : B → punctured P} (hc : IsCoveringMap π)
    (H : D.Branches π)
    (b : (D.sheets ℤ).Total) (hb : Positive (D.X b.proj) r b.label) (m d : ℕ)
    {t : ℝ} (W : PuncturedLine (puncturedCover P (π b.proj)) P (point (π b.proj)) t)

namespace Family

/-- Compute the chosen depth from the reduced degree bound,
initial energy and parameter configuration. -/
def depth (r d : ℕ) (t : ℝ) (P : Finset ℂ) : ℝ :=
  wordDepth (gradientCost q) P.card d t (D.energy b r (D.start b))

/-- Test each fiber over the compact truncation and the marked
point at twice the common depth. -/
def EnoughPrecision (r : ℕ) : Prop :=
  let T := D.depth b r d t P
  ∀ x : B, (π x).val ∈ insert (π b.proj).val (Cutoff.depthRegion P W.cuspScale.ε W.cuspScale.R (2*T)) →
    Separates (D.X x) r m (2*T)

variable [T2Space B] [MeasurableSpace (D.system b).Total] [BorelSpace (D.system b).Total]

include H hb in
theorem degree_eq_of_flux {ν : Measure (D.system b).Total}
    (hf : (D.atlas b π hc).WeakFlux (D.energy b r) ν)
    (hdeg : 1 ≤ d) (hfin : (D.fiber (D.reduced m b) π).Finite) (hd : (D.fiber (D.reduced m b) π).ncard ≤ d)
    (hs : D.EnoughPrecision b m d W r) :
    (D.fiber b π).Finite ∧ (D.fiber b π).ncard = (D.fiber (D.reduced m b) π).ncard := by
  let T := D.depth b r d t P
  let A := D.atlas b π hc
  let p := D.projected b π
  let p' := D.projected (D.reduced m b) π
  let S := Cutoff.depthRegion P W.cuspScale.ε W.cuspScale.R (2*T)
  let g := D.reduce m b
  let u : p ⁻¹' {π b.proj} := ⟨D.start b,rfl⟩
  have hg : g u.val = D.start (D.reduced m b) := rfl
  have hG : A.GradientBound A.area (D.energy b r) (fun z => gradientCost q * W.cuspScale.uniformDensity z) := by
    refine fun _ _ => .of_forall fun x => ?_
    have h : A.proj x ∉ P := (π x.proj).property
    obtain ⟨F,hF,hm,hf',hv⟩ := W.cuspScale.exists_uniform_disk h
    have hh := D.gradient_disk H b hb A (fun _ => rfl) hc x hF hm hf'
      (norm_pos_iff.mp (hv.symm ▸ W.cuspScale.uniformSpeed_pos h))
    rwa [hv,div_eq_mul_inv] at hh
  have hL : A.LowFibers (D.energy b r) S (2*T) d :=
    D.low_fibers m b hb (Subtype.val ∘ π) (fun _ => rfl) (fun x h => hs x (.inr h))
      (fun z _ => ⟨(D.reduced_fibers π hc m b hfin z).1,(D.reduced_fibers π hc m b hfin z).2.trans hd⟩)
  have hi : {x | g x = g u.val ∧ D.energy b r x ≤ 2*T}.Subsingleton := by
    intro x hx y hy
    have he : x.proj = b.proj := congrArg Sheets.Total.proj hx.1
    exact D.separated m b hb (hs x.proj (.inl (congrArg (Subtype.val ∘ π) he))) hx.2 hy.2 (hx.1.trans hy.1.symm)
  have hr : reachedFiber p' (g u.val) = D.fiber (D.reduced m b) π := by rw [hg]; exact D.reached_eq _ π
  have hh := reachedFiber_of_wordDepth W (D.cover_projected b π hc) u (gradientCost_pos H.npos) hdeg
    A.euclidean_area (D.regular_energy H b hb A (fun _ => rfl)) (D.energy_pos b r hb)
    hG hf hL (D.continuous_reduce m b)
    (D.cover_projected _ π hc) (fun _ => rfl) hi (hr.symm ▸ hfin) (hr.symm ▸ hd)
  rwa [show reachedFiber p u.val = D.fiber b π from D.reached_eq b π,hr] at hh

end Family

end
end ZilberPink.Energy.Characters
