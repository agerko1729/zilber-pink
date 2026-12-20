import ZilberPink.HorizontalJetComparison
import ZilberPink.ABZComponents

/-!
# Containment of the comparison component in a fixed arithmetic input
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open Precision Separation
open scoped Matrix.Norms.Frobenius

theorem optima_eq_of_descent (hs : M.Smooth) {A : Set X}
    (hd : ∀ Z ∈ optima V.data.e (inside A), Chow.DefinedOverAlgebraics M.chow (Z : Set X)) :
    optima V.data.e (inside A) = optima V.data.e (M.arithmeticInside A) := by
  apply V.optima_eq_arithmetic_of_dominates
  intro Z hz
  have hi := sdim_strictMono hs.1
  obtain ⟨T,hT,hzt,ht⟩ := exists_optimal_above sdim V.data.e (inside A) (sdim (whole X))
    (fun _ _ => hi.monotone (le_whole _)) (fun _ _ _ _ h => hi h) hz
  exact ⟨T,⟨hT.1,hd _ hT⟩,hzt,ht⟩

namespace ArithmeticPatch

variable {d : ℕ} {L : M.ImmersedPlot (whole X) x d} {D : V.ArithmeticPatch L}
  {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {s : ℕ → Vec (n+r*r)}

/-- Fixed arithmetic equations survive the small displacement from
a sample to a representative. The entire base component satisfies them. -/
theorem Representative.component_inside {A : Set X} (P : D.Representative I u g y s)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hA : Chow.DefinedOverAlgebraics M.chow A) (ha : ∀ᶠ a in (I : Filter ℕ), y a ∈ A) :
    ∀ᶠ a in (I : Filter ℕ), (P.B.Y a : Set X) ⊆ A := by
  have hxi : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  let t := (L.g ∘ L.q ∘ FrameTuple.base n r) ∘ s
  have hP := D.residue_baseSamples hM hu hy P.close P.gap P.N
  have hc (i) : Negligible I u g (fun a => M.chart L.j (y a) i - M.chart L.j (t a) i) := by
    apply (P.close (Fin.castAdd (r*r) i)).congr
    filter_upwards [P.chart hM hu hy] with a h
    have he : FrameTuple.base n r (D.graph (y a)) = M.chart L.j (y a) := FrameTuple.base_pack _ _
    exact congrArg₂ (· - ·) (congrFun he i) (congrFun h.symm i)
  have hm (i) : Moderate I u g (fun a => M.chart L.j (y a) i) :=
    Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp ((M.continuousAt_chart hxi).tendsto.comp hy) i)
  have ht := hP.mem_of_negligible hu hm hc hA (ha.and (hy.eventually ((M.isOpen_points_chart L.j).mem_nhds hxi)))
  exact P.B.inside_of_defined hP hu.2 hA ht

end ArithmeticPatch

end
end ZilberPink.Coordinates.Variation
