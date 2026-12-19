import ZilberPink.AARHeight
import ZilberPink.ABCDetector
import ZilberPink.AAWEstimate

/-!
# Low detectors at the actual marking

The constant relating marked and intrinsic heights is local
and does not depend on the subvariety. Finitely many formats
allow the ultrafilter to select a single format.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r
local notation "π" => FrameTuple.base n r
local notation "b" => L.g ∘ L.q ∘ π

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

theorem exists_small_detector (hs : M.Smooth) (hu : Tendsto u (I : Filter ℕ) atTop)
    {Y : ℕ → Subvariety X} {k : ℕ}
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hb : ∀ᶠ a in (I : Filter ℕ), Nonempty (M.ImmersedPlot (Y a) (y a) k))
    (hh : Subpower I (V.intrinsicHeight ∘ Y) u) :
    let f := basisFormats r (MatrixWords.characterDegree V.weight V.label)
    ∃ j : Fin (3*f.2+1), ∃ v : ℕ → Word r f.1 j.val → ℂ,
      ∀ᶠ a in (I : Filter ℕ), DetectsWithin (v a) (V.germGroup (Y a) D.i (y a)) (u a) := by
  classical
  let f := basisFormats r (MatrixWords.characterDegree V.weight V.label)
  obtain ⟨c,hc⟩ := V.near_intrinsicHeight_marked hs D.mem
  have hcost : ∀ᶠ a in (I : Filter ℕ), c * V.intrinsicHeight (Y a) ≤ u a := by
    simpa only [pow_one,Function.comp_apply] using (subpower_const hu c).mul hh 1
  let P (a) (j : Fin (3*f.2+1)) (v : Word r f.1 j.val → ℂ) :=
    DetectsWithin v (V.germGroup (Y a) D.i (y a)) (u a)
  have he : ∀ᶠ a in (I : Filter ℕ), ∃ j v, P a j v := by
    filter_upwards [hb,(V.openPatch _ _ D.mem).eventually_of_tendsto hy,
      hc.near.eventually_of_tendsto hy,hcost] with a hp hi hv hh
    obtain ⟨Q⟩ := hp
    obtain ⟨t,ht,ht',hc',hm,he,_⟩ := V.exists_reference_near hs Q.toLocalPlot hi hv
    unfold P
    rw [he]
    exact exists_detectsWithin (V.polarized _ _ ht') ((hc' _ ht ht' hm).trans hh)
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp he
  let v := fun a => if h : ∃ v, P a j v then h.choose else 0
  refine ⟨j,v,hj.mono fun a ha => ?_⟩
  change P a j (v a)
  rw [show v a = ha.choose from dif_pos ha]
  exact ha.choose_spec

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
