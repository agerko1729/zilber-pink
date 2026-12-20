import ZilberPink.LogarithmicJetEstimate
import ZilberPink.ABMReference

/-!
# Flag equations from a nearby Hodge reference

The gap representative and both implicit systems remain
unchanged after negligible displacement. Apply the low
flag tests at the nearby point and the jet and tangent
tests at the original point, as in LogarithmicJetEstimate.
The reference may come from a singular subvariety.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


theorem marked_frames_of_incidence {Z : ℕ → Subvariety X} (hs : M.Smooth)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hb : ∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X))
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
    obtain ⟨z,hz,hi,hC,hm,_,hr,_,T,hT,hf'⟩ := V.exists_orbit_reference hs hB hf.1 hC
    refine ⟨⟨z,hi⟩,(hC _ hz hi hm).trans hu,hr.le,?_⟩
    rw [frameValue_flagVariables]
    refine ⟨hf.2.1,fun _ h => h _ ⟨hf.2.1,T,realIdentityGroup_subset hT,?_⟩⟩
    exact fun p => (hf.2.2 p).trans (hf' p)
  let z := fun a => if h : ∃ z, P a z then h.choose else ⟨x,D.mem⟩
  refine ⟨fun a => V.H D.i (z a).val,fun a => V.polarized _ _ (z a).property,he.mono fun a ha => ?_⟩
  change P a (z a)
  rw [show z a = ha.choose from dif_pos ha]
  exact ha.choose_spec

theorem HasRankJetTest.defect_le_of_nearby_witness {D : V.ArithmeticPatch L}
    {Z : ℕ → Subvariety X} (hj : D.HasRankJetTest I u g y Z)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    {k : ℕ} {W : ℕ → Matrix (Fin ν) (Fin k) ℂ} {s : Fin k → Fin n}
    (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = k)
    (hW : Samples I u g (D.graph ∘ y) W)
    (hb : ∀ᶠ a in (I : Filter ℕ), ∃ B : M.ImmersedPlot (Z a) (y a) k,
      B.GraphBasis L.j D.graph (FrameTuple.baseMatrix n r) s (W a))
    {w : ℕ → X} {Y : ℕ → Subvariety X}
    (hw : Tendsto (M.point ∘ w) (I : Filter ℕ) (𝓝 (M.point x)))
    (hnear : ∀ i, Negligible I u g (fun a => M.chart L.j (w a) i - M.chart L.j (y a) i))
    (hY : ∀ᶠ a in (I : Filter ℕ), w a ∈ (Y a : Set X) ∧ V.data.a (Y a) ≤ V.data.a (Z a))
    {v : ℕ → ℕ} (hv : Subpower I v u)
    (hh : ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (Y a) ≤ 2^(v a)) :
    ∃ z, ∃ P : D.Representative I u g y z, ∀ᶠ a in (I : Filter ℕ), V.data.e (P.B.Y a) ≤ V.data.e (Z a) := by
  obtain ⟨z,P,hj⟩ := hj
  have hxi : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have hA : AnalyticAt ℂ D.lift (M.chart L.j x) := FrameTuple.analytic_pack analyticAt_id
    (fun i j => (D.analytic i j).comp_of_eq L.analytic L.origin)
  have hc (i) : Negligible I u g (fun a => D.graph (w a) i - z a i) := by
    have h : Negligible I u g (fun a => D.graph (w a) i - D.graph (y a) i) :=
      negligible_analytic_coords hu ((M.continuousAt_chart hxi).tendsto.comp hw) hnear hA i
    simpa only [sub_add_sub_cancel] using h.add hu (P.close i)
  let Q : D.Representative I u g w z := ⟨hc,P.gap,P.N,P.B⟩
  obtain ⟨B,hB,hb'⟩ := D.marked_frames_of_incidence hs hw (hY.mono fun _ h => h.1) hh
  simp only [frameValue_flagVariables] at hb'
  obtain ⟨F,hF⟩ := Q.chartFlag_tests_of_bits hM hu hw hv hB (fun a => V.data.a (Z a))
    (hb'.mono fun _ h => h.1) ((hb'.and hY).mono fun _ h => h.1.2.1.trans h.2.2) (hb'.mono fun _ h => h.2.2)
  have he (a) : Q.chartFlag a = P.chartFlag a := rfl
  simp only [he] at hF
  obtain ⟨t,ht,_,_,_,hm⟩ := P.chartFlag_domain hM hu hy hs
  refine ⟨z,P,?_⟩
  filter_upwards [hd,P.rank_at_chartFlag hM hu hy hs,P.corrected_directions hM hu hy hW hb,
    P.component_parameters hM hu hy,P.chart_rank hM hu hy,P.chartFlag_parameters hu hy,hF,hm,hj]
    with a hd hG hv hp hr hφ hF hm hj
  obtain ⟨hG,hdim,hR⟩ := hG
  obtain ⟨v,hi,hk⟩ := hv
  obtain ⟨hd',p,S,H,hp,hp₀,hS,hH,he,hU⟩ := hp
  have hv : LinearIndependent ℂ (fun i => fderiv ℂ p 0 (v i)) := by
    have hh : DifferentiableAt ℂ H (p 0) := by rw [hp₀]; exact hH.differentiableAt
    rw [he.fderiv_eq,fderiv_comp _ hh hp.differentiableAt,hp₀] at hi
    exact LinearIndependent.of_comp (fderiv ℂ H 0).toLinearMap hi
  have hZ : sdim (Z a) = k := congrArg (fun u : ℕ => (u : ℤ)) hd
  change V.data.a (P.B.Y a) - sdim (P.B.Y a) ≤ V.data.a (Z a) - sdim (Z a)
  by_cases h : V.data.a (Z a) < V.data.a (P.B.Y a)
  swap
  · have hk : k ≤ Locus.dimension P.B.N.s := by simpa using hv.fintype_card_le_finrank
    omega
  obtain ⟨h₀,T,hT,hstep⟩ := hm
  have hpol := (V.polarized D.i t ht).of_realIdentityGroup hT
  have hf := hF.self_of_nhds
  have hw := (weight_zero_iff_filtered hpol (F a).D.integral.real h₀ hstep).mpr hf.2.1
  have hA := rational_pointGroup V.weight V.label (B a) (hB a).basis
  obtain ⟨m,hm,hb⟩ := Jets.restricted_of_horizontal hG (F a).D hA hφ.1 hφ.2.1 hp hp₀ hS hU
    h₀ hpol.basis hstep hw hr.2.2 v hv hk (hF.mono fun _ h => h.2.1)
  have hk' : V.data.g (P.B.Y a) ≤ m := by
    rcases hj h with h | ⟨l,s,hs,h⟩
    · simp only [h,Nat.zero_le]
    by_contra! hn
    exact h.not_ge ((hm.weight_bound l s).trans (Nat.add_le_add_left (Nat.pow_le_pow_right hs hn) _))
  rw [hdim] at hb
  have hle : Filtered.rank (parabolicSpace V.label (P.chartFlag a 0)) (lieSpace hA) ≤ V.data.a (Z a) := hf.2.2
  omega

theorem HasDropJetTest.defect_le_of_nearby_witness {D : V.ArithmeticPatch L} (hj : D.HasDropJetTest I u g y)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    {k : ℕ} {Z : ℕ → Subvariety X} {W : ℕ → Matrix (Fin ν) (Fin k) ℂ} {s : Fin k → Fin n}
    (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = k)
    (hW : Samples I u g (D.graph ∘ y) W)
    (hb : ∀ᶠ a in (I : Filter ℕ), ∃ B : M.ImmersedPlot (Z a) (y a) k,
      B.GraphBasis L.j D.graph (FrameTuple.baseMatrix n r) s (W a))
    {w : ℕ → X} {Y : ℕ → Subvariety X}
    (hw : Tendsto (M.point ∘ w) (I : Filter ℕ) (𝓝 (M.point x)))
    (hnear : ∀ i, Negligible I u g (fun a => M.chart L.j (w a) i - M.chart L.j (y a) i))
    (hY : ∀ᶠ a in (I : Filter ℕ), w a ∈ (Y a : Set X) ∧ V.data.a (Y a) ≤ V.data.a (Z a))
    {v : ℕ → ℕ} (hv : Subpower I v u)
    (hh : ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (Y a) ≤ 2^(v a)) :
    ∃ z, ∃ P : D.Representative I u g y z, ∀ᶠ a in (I : Filter ℕ), V.data.e (P.B.Y a) ≤ V.data.e (Z a) := by
  have hm : ∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X) := by
    filter_upwards [hb] with a h
    obtain ⟨B,_⟩ := h
    exact B.center ▸ B.lands.self_of_nhds
  exact (hj.rankTest hm).defect_le_of_nearby_witness hs hM hu hy hd hW hb hw hnear hY hv hh

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
