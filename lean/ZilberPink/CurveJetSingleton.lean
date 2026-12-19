import ZilberPink.RationalJetRank
import ZilberPink.SingletonResidue
import ZilberPink.CurveOptima
import ZilberPink.SingularLocus
import ZilberPink.ABFEstimate

/-!
# Mean orders on numerical point samples of a curve
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} {D : V.ArithmeticPatch L}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X}

/-- The patches are fixed before choosing the sequence.
No small sections, containment or displacement are required.
A single order and degree suffice, and only on full base
components of sequences with an orbit drop of at least two. -/
def HasPointJetBounds (V : Variation M r) : Prop :=
  ∀ x : X, ∃ (d : ℕ) (L : M.ImmersedPlot (whole X) x d) (D : V.ArithmeticPatch L),
    ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ), (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
      ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
        (∀ a, V.pointOrbitRank (y a) + 2 ≤ V.data.a (whole X)) →
        ∀ h : ℕ, ∃ g : ℝ, (h : ℝ) ≤ g ∧ D.HasWholeJetTest I u g y

theorem JetEstimates.hasPointJetBounds (h : V.JetEstimates) (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    V.HasPointJetBounds := by
  intro x
  obtain ⟨d,L,D,hD⟩ := h.patch x
  refine ⟨d,L,D,fun I u hi hu y hy _ k => ?_⟩
  obtain ⟨g,hg,_,h⟩ := hD I u hi hu k
  exact ⟨g,hg.le,(h y hy).wholeJetTest hs hM ⟨(Nat.cast_nonneg _).trans hg.le,hu⟩ hy⟩

private theorem immersed_point [T1Space X] (M : ProjectiveModel X n) (x : X) :
    Nonempty (M.ImmersedPlot (ZilberPink.point x) x 0) := by
  have hm : IsMin (ZilberPink.point x) := by
    intro C hC
    obtain ⟨t,ht⟩ := C.isIrreducible.nonempty
    exact singleton_subset_iff.mpr ((show t = x from hC ht) ▸ ht)
  obtain ⟨y,hy,h⟩ := M.exists_immersedPlot (ZilberPink.point x)
  rw [show y = x from hy,Order.height_eq_zero.mpr hm] at h
  exact h

theorem ArithmeticPatch.HasWholeJetTest.singleton_locus (hj : D.HasWholeJetTest I u g y)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hd : sdim (whole X) ≤ 1)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hr : ∀ᶠ a in (I : Filter ℕ), V.pointOrbitRank (y a) + 2 ≤ V.data.a (whole X))
    (hh : ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (M.pointsOf y a) ≤ u a) :
    ∃ (b : ℕ → X) (B : ProjectiveModel.BaseLocus (M := M) I u L.j (M.pointsOf b) b),
      M.BaseSamples I u g L.j (M.pointsOf b) b ∧ B.Y =ᶠ[(I : Filter ℕ)] M.pointsOf b ∧
      (∀ i, Moderate I u g (fun a => M.chart L.j (b a) i)) ∧
      ∀ i, Negligible I u g (fun a => M.chart L.j (y a) i - M.chart L.j (b a) i) := by
  letI := M.t1
  have hd' : (d : ℤ) ≤ 1 := by rw [M.immersedPlot_dimension L]; exact hd
  obtain ⟨z,P,hP⟩ := hj.orbit_drop hs hM hu hy (.of_forall fun a => immersed_point M (y a)) hh
  let b := (L.g ∘ L.q ∘ FrameTuple.base n r) ∘ z
  have hne : ∀ᶠ a in (I : Filter ℕ), P.B.Y a ≠ whole X := by
    filter_upwards [hP,hr] with a hP hr he
    have h := hP he
    change V.data.a (whole X) ≤ (d : ℤ) + V.data.a (ZilberPink.point (y a)) at h
    rw [V.domain_point] at h
    omega
  refine ⟨b,P.B,D.residue_baseSamples hM hu hy P.close P.gap P.N,
    P.B.eq_points_of_ne_whole hd hne,P.moderate_base hM hu hy,fun i => ?_⟩
  apply (P.close (Fin.castAdd (r*r) i)).congr
  filter_upwards [P.chart hM hu hy] with a ha
  have he : FrameTuple.base n r (D.graph (y a)) = M.chart L.j (y a) := FrameTuple.base_pack _ _
  exact congrArg₂ (· - ·) (congrFun he i) (congrFun ha.symm i)

end
end ZilberPink.Coordinates.Variation
