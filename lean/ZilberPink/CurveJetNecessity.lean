import ZilberPink.CurveJetCost
import ZilberPink.ABHDisplace

/-!
# The whole-component test for finitely many arithmetic exceptions

If only finitely many numerical points occur and they all descend,
the low loci of any convergent sequence of them are eventually
proper. The whole-component test then makes no demand on orders.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hd : sdim (whole X) ≤ 1)

theorem numericalHeightBound_of_finite (hf : V.data.numerical.Finite) : V.NumericalHeightBound := by
  obtain ⟨N,hN⟩ := (hf.image V.intrinsicHeight).bddAbove
  refine ⟨N,fun Z hz _ => (hN (mem_image_of_mem _ hz)).trans ?_⟩
  exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _)

include hs hM hd in
theorem hasPointJetBounds_of_finite
    (hp : ∀ x, ∃ (d : ℕ) (L : M.ImmersedPlot (whole X) x d), Nonempty (V.ArithmeticPatch L))
    (hf : V.data.numerical.Finite)
    (ha : ∀ Z ∈ V.data.numerical, Chow.DefinedOverAlgebraics M.chow (Z : Set X)) : V.HasPointJetBounds := by
  classical
  letI := M.t1
  intro x
  obtain ⟨d,L,⟨D⟩⟩ := hp x
  refine ⟨d,L,D,?_⟩
  intro I u _ hu y hy hr k
  have hu' : 0 ≤ (k : ℝ) ∧ Tendsto u (I : Filter ℕ) atTop := ⟨Nat.cast_nonneg _,hu⟩
  obtain ⟨z,⟨P⟩⟩ := D.exists_representative hM hu' hy
  let b := (L.g ∘ L.q ∘ FrameTuple.base n r) ∘ z
  have hb := D.residue_baseSamples hM hu' hy P.close P.gap P.N
  have hj := (L.recovers.eventually_of_tendsto hy).mono fun a h => (h (mem_univ _)).1
  have hc (i) : Negligible I u k (fun a => M.chart L.j (y a) i - M.chart L.j (b a) i) := by
    apply (P.close (Fin.castAdd (r*r) i)).congr
    filter_upwards [P.chart hM hu' hy] with a h
    have he : FrameTuple.base n r (D.graph (y a)) = M.chart L.j (y a) := FrameTuple.base_pack _ _
    exact congrArg₂ (· - ·) (congrFun he i) (congrFun h.symm i)
  have hm (i) : Moderate I u k (fun a => M.chart L.j (y a) i) := by
    have h : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
    exact Sampling.moderate_of_limit hu' (tendsto_pi_nhds.mp ((M.continuousAt_chart h).tendsto.comp hy) i)
  haveI := hf.fintype
  have he : ∀ᶠ a in (I : Filter ℕ), ∃ Z : V.data.numerical, y a ∈ (Z.val : Set X) :=
    .of_forall fun a => ⟨⟨ZilberPink.point (y a),
      (V.point_numerical_iff_curve hd (hs.2.analyticCover M.classicallyConnected) _).mpr (hr a)⟩,rfl⟩
  obtain ⟨Z,hZ⟩ := Ultrafilter.eventually_exists_iff.mp he
  have ht := hb.mem_of_negligible hu' hm hc (ha _ Z.property) (hZ.and hj)
  refine ⟨k,le_rfl,z,P,?_⟩
  filter_upwards [P.B.inside_of_defined hb hu (ha _ Z.property) ht] with a hle he
  have heq : Z.val = whole X := le_antisymm (le_whole _) (he ▸ hle)
  have h := Z.property.2
  rw [heq] at h
  exact (lt_irrefl _ h).elim

end
end ZilberPink.Coordinates.Variation
