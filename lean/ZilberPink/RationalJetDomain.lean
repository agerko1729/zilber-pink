import ZilberPink.RationalJetFlags
import ZilberPink.AARReference

/-!
# Generic domain at a comparison center

A comparison representative need not be on the frame graph. Fixed
integer equations for the generic group still put its center in
the real flag orbit when it approaches a period point.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


theorem near_wholeGroup :
    M.Near x (fun t => V.germGroup (whole X) D.i t = V.germGroup (whole X) D.i x ∧
      V.markedGroup D.i t ⊆ V.germGroup (whole X) D.i x) := by
  obtain ⟨v,_,_,he⟩ := V.exists_groupGerm_test L.toLocalPlot D.mem
  have hx := he.self (Set.mem_univ x)
  obtain ⟨b,_,_,hb,hg⟩ := V.germGroup_attained L.toLocalPlot D.mem
  refine (he.and hg).mono fun t ⟨ht,hg⟩ => ⟨?_,hb.symm ▸ (hg (Set.mem_univ t)).2⟩
  have hr : {G | V.GroupGerm (whole X) D.i G t} = {G | V.GroupGerm (whole X) D.i G x} :=
    Set.ext fun G => (ht (Set.mem_univ t) G).trans (hx G).symm
  unfold germGroup
  rw [hr]

namespace Representative

variable {D} (P : D.Representative I u g y z)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))


include hu hy in
theorem jetGroup_whole : ∀ᶠ a in (I : Filter ℕ), P.B.Y a = whole X →
    P.jetGroup a = V.germGroup (whole X) D.i x := by
  have ht := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto.comp (P.limit hu hy)
  have hn := D.near_wholeGroup
  nth_rw 1 [← L.center] at hn
  filter_upwards [ht.eventually (L.plot.eventually_of_near hn)] with a h he
  unfold jetGroup
  rw [he]
  exact h.1

include hM hu hy in
theorem chartFlag_domain (hs : M.Smooth) :
    ∃ t : X, ∃ ht : t ∈ V.patch D.i, V.germGroup (whole X) D.i x = V.markedGroup D.i t ∧
      Module.finrank ℂ (V.chartLieSpace ht) = V.data.g (whole X) ∧
      Filtered.rank (parabolicSpace V.label (V.H D.i t)) (V.chartLieSpace ht) = V.data.a (whole X) ∧
      ∀ᶠ a in (I : Filter ℕ), P.chartFlag a 0 ∈
        orbitFrames V.label (realIdentityGroup (V.markedGroup D.i t)) (V.H D.i t) := by
  obtain ⟨t,_,ht,_,hm,he,hr,hx⟩ := V.exists_reference_near hs L.toLocalPlot D.mem (V.openPatch _ _ D.mem)
  have hG := V.markedGroup_rational ht
  have hB := V.polarized D.i t ht
  have hT := torus_le_pointGroup V.weight V.label (V.H D.i t)
  obtain ⟨C,N,_,h⟩ := uniform_flagSystem_of_basisHeight r (MatrixWords.characterDegree V.weight V.label)
  obtain ⟨F,_,_,_,_,hd,hb⟩ := h V.weight V.label le_rfl hB (V.data.a (whole X))
  let S := flagVariables n r
  have hlow : LowHeightList I u (fun _ => F.pullback S) := by
    apply lowHeightList_bind₁_of_integral S hu.2 (.of_forall fun _ => hd)
      (N := 0) (C := C * (1 + (pointBasisHeight V.weight V.label (V.H D.i t) : ℝ)) ^ N)
    simp only [pow_zero,mul_one]
    exact .of_forall fun _ => hb
  have hflag := D.near_flagGraph.self
  have h₀ : D.residueFlag (D.graph x) ∈ polarizedFrames V.weight V.label (V.Q D.i) :=
    ⟨hflag.2.1,_,V.polarized _ _ D.mem,hflag.2.2⟩
  have h₁ : D.residueFlag (D.graph x) ∈ orbitFrames V.label (realIdentityGroup (V.markedGroup D.i t)) (V.H D.i t) := by
    obtain ⟨_,T,hT,he⟩ := hx
    exact ⟨hflag.2.1,T,hT,fun p => (hflag.2.2 p).trans (he p)⟩
  have hw := F.D.eventually_real_orbit_iff_at hG hB hT h₀ h₁
  have hz : ∀ᶠ a in (I : Filter ℕ), ∀ q ∈ F.pullback S, eval (D.flagGraph (y a)) q = 0 := by
    have hv := D.analytic_residueFlag.continuousAt.tendsto.comp (D.germAnalytic_graph.continuousAt.tendsto.comp hy)
    filter_upwards [D.near_flagGraph.eventually_of_tendsto hy,D.near_wholeGroup.eventually_of_tendsto hy,
      hv.eventually hw] with a hf hg hw
    rw [he] at hg
    have hs := F.D.mem_filteredFrames_of_torus (V.polarized _ _ hf.1)
      ((torus_le_pointGroup _ _ _).trans hg.2) hf.2.1 hf.2.2
    obtain ⟨_,T,hT,hstep⟩ := hw.mpr hs
    apply (F.eval_pullback S _).mpr
    rw [frameValue_flagVariables]
    exact F.vanishes hr.le ⟨hf.2.1,fun _ h => h _ ⟨hf.2.1,T,realIdentityGroup_subset hT,hstep⟩⟩
  refine ⟨t,ht,he,(V.chart_finrank ht).symm.trans hm,hr,?_⟩
  have hv := P.chartFlag_limit hu hy
  have hi := continuous_id.matrix_det.continuousAt.eventually_ne D.det_residueFlag_ne
  filter_upwards [P.flagGraph_locus hM hu hy hlow hz,hv.eventually hw,hv.eventually hi] with a h hw hi
  have he := (F.eval_pullback S _).mp h.self_of_nhds
  rw [frameValue_flagVariables] at he
  exact hw.mpr ⟨hi,((F.test _ hi).mpr he).1⟩

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
