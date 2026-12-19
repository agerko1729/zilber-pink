import ZilberPink.AARReference
import ZilberPink.AARGraph
import ZilberPink.AATComparison

/-!
# Uniform marked reference heights on a fixed patch
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {y : ℕ → X} {Z : ℕ → Subvariety X} {k : ℕ}

theorem exists_marked_frames (hs : M.Smooth)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hb : ∀ᶠ a in (I : Filter ℕ), Nonempty (M.ImmersedPlot (Z a) (y a) k))
    (hh : ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (Z a) ≤ u a) :
    ∃ (H : ℕ → Mat r) (hH : ∀ a, Polarized V.weight V.label (V.Q D.i) (H a)),
      ∀ᶠ a in (I : Filter ℕ), pointBasisHeight V.weight V.label (H a) ≤ u a ∧
        Filtered.rank (parabolicSpace V.label (H a))
          (lieSpace (rational_pointGroup V.weight V.label (H a) (hH a).basis)) ≤ V.data.a (Z a) ∧
        frameValue (flagVariables n r) (D.flagGraph (y a)) ∈
          arithmeticFrameClosure (orbitFrames V.label (pointGroup V.weight V.label (H a)) (H a)) := by
  classical
  obtain ⟨C,hC⟩ := V.near_intrinsicHeight_marked hs D.mem
  let P (a) (z : V.patch D.i) :=
    pointBasisHeight V.weight V.label (V.H D.i z.val) ≤ u a ∧
    Filtered.rank (parabolicSpace V.label (V.H D.i z.val)) (V.chartLieSpace z.property) ≤ V.data.a (Z a) ∧
    frameValue (flagVariables n r) (D.flagGraph (y a)) ∈
      arithmeticFrameClosure (orbitFrames V.label (V.markedGroup D.i z.val) (V.H D.i z.val))
  have he : ∀ᶠ a in (I : Filter ℕ), ∃ z, P a z := by
    filter_upwards [hb,D.near_flagGraph.eventually_of_tendsto hy,hC.near.eventually_of_tendsto hy,hh C]
      with a hB hf hC hu
    obtain ⟨B⟩ := hB
    obtain ⟨z,hz,hi,hC,hm,_,hr,_,T,hT,hf'⟩ := V.exists_reference_near hs B.toLocalPlot hf.1 hC
    refine ⟨⟨z,hi⟩,(hC _ hz hi hm).trans hu,hr.le,?_⟩
    rw [frameValue_flagVariables]
    refine ⟨hf.2.1,fun _ h => h _ ⟨hf.2.1,T,realIdentityGroup_subset hT,?_⟩⟩
    exact fun p => (hf.2.2 p).trans (hf' p)
  let z := fun a => if h : ∃ z, P a z then h.choose else ⟨x,D.mem⟩
  refine ⟨fun a => V.H D.i (z a).val,fun a => V.polarized _ _ (z a).property,he.mono fun a ha => ?_⟩
  change P a (z a)
  rw [show z a = ha.choose from dif_pos ha]
  exact ha.choose_spec

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
