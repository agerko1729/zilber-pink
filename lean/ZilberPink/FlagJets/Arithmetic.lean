import ZilberPink.FlagJets.Generic
import ZilberPink.BKUFieldLineSmall

/-!
# Algebraic flag jets from a filtered connection on the encoding arc

Use the inverse comparison matrix at zero as the initial basis. The
comparison matrix itself can be transcendental. The hypothesis on
the arc concerns the connection and filtration in the same frame.
-/

namespace ZilberPink.Coordinates.FlagJets
open Matrix Filter Fuchsian PlaneFlag PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {d r N : ℕ} {P : Finset ℂ} {A G : ℂ → Mat r}

private theorem algebraic_chart (ha : ArithmeticRegular P A) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hz : 0 ∉ P) (h₀ : G 0 = 1) (heq : ∀ᶠ t in 𝓝 0, HasDerivAt G (A t * G t) t)
    (a : Fin r → ℤ) (i j : Fin r) (k : ℕ) :
    iteratedDeriv k (fun t => LowerGauge.sliceCoordinates a 1 (G t)⁻¹ i j) 0 ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨n, B, hB, he⟩ := ha
  let q := polePolynomial P ^ n
  have hv t : q.eval t = poles P t ^ n := by simp only [q, Polynomial.eval_pow, eval_polePolynomial]
  have hq : ∀ l, IsAlgebraic ℚ (q.coeff l) := by
    apply algebraic_coefficients_of_equivariant hp
    intro σ t _
    rw [hv, hv, map_pow, arithmetic_poles hp]
  let D := fun u : Fin r × Fin r => (B u.1 u.2).natDegree
  let E : Equation r (max q.natDegree (Finset.univ.sup D)) :=
    { q := q
      p := B
      q_degree := le_max_left ..
      p_degree := fun i j => (Finset.le_sup (f := D) (Finset.mem_univ (i, j))).trans (le_max_right ..)
      ordinary := by rw [hv]; exact pow_ne_zero _ ((poles_ne_zero _ _).mpr hz)
      F := G
      basis := by simp [h₀]
      analytic := Complex.analyticAt_iff_eventually_differentiableAt.mpr (heq.mono fun _ ht => ht.differentiableAt)
      ode := by
        filter_upwards [heq, P.finite_toSet.isClosed.isOpen_compl.eventually_mem hz] with t ht ht'
        have hh : A t = (q.eval t)⁻¹ • evaluate B t := by
          ext i j
          rw [he t ht', hv, div_eq_inv_mul]
          rfl
        rwa [hh, smul_mul] at ht }
  have hf : ∀ i j, E.F 0 i j ∈ algebraicClosure ℚ ℂ := by
    intro i j
    change G 0 i j ∈ _
    simp only [h₀, Matrix.one_apply]
    split_ifs <;> simp
  have hd := E.jet_mem a (algebraicClosure ℚ ℂ) (fun l => mem_algebraicClosure_iff.mpr (hq l))
    (fun i j l => mem_algebraicClosure_iff.mpr (hB i j l)) hf i j k
  simpa only [Equation.chart, E, h₀, mul_one] using hd

open AffinePrincipal
variable {p : PrimeChart.Pol d} (V : Variation (model p) r) (x : part p)

/-- A single arithmetic filtered realization gives algebraic jets
in every algebraic direction, in one common central basis. -/
theorem algebraic_ray_jets (h : Determines V.label p.totalDegree N)
    (hp : ∀ t ∈ punctures x N, IsAlgebraic ℚ t)
    (D : Realization (V.pullback (regular_arcMap x N)) A)
    (ha : ArithmeticRegular (punctures x N) A)
    (he : ∀ y q, D.filtration y q = step V.label 1 q) :
    ∃ F, Normalized V x (D.C (AffineLine.of 0 (zero_notMem_punctures x N)) 0)⁻¹ F ∧
      ∀ v : Vec d, (∀ i, IsAlgebraic ℚ (v i)) → ∀ i j k, IsAlgebraic ℚ (rayJet F v i j k) := by
  let P := punctures x N
  have hz : 0 ∉ P := zero_notMem_punctures x N
  let o := AffineLine.of 0 hz
  have ho : arcMap x N o = x := arcMap_zero x N _
  have hi : IsUnit (D.C o 0).det := isUnit_iff_ne_zero.mpr (D.det o)
  let C := (D.C o 0)⁻¹
  have hc : C.det ≠ 0 := ((D.C o 0).isUnit_nonsing_inv_det hi).ne_zero
  let G := fun t => D.C o t * C
  have h₀ : G 0 = 1 := mul_nonsing_inv _ hi
  have hd : ∀ᶠ t in 𝓝 0, (D.C o t).det ≠ 0 ∧ HasDerivAt (D.C o) (A t * D.C o t) t := D.equation_near o
  have hg : ∀ᶠ t in 𝓝 0, HasDerivAt G (A t * G t) t := by
    filter_upwards [hd] with t ht
    simpa only [G, mul_assoc] using ht.2.mul_const C
  have hs (B E : Mat r) (q : ℤ) : step V.label (B*E) q = B.mulVec '' step V.label E q :=
    columnSpace_mul ..
  have hstep : ∀ᶠ t in 𝓝 0, ∀ q,
      step V.label (C * (G t)⁻¹) q = step V.label (V.H x (shift x (arc d N t))) q := by
    filter_upwards [hd, D.filtration_disk_near o, P.finite_toSet.isClosed.isOpen_compl.eventually_mem hz]
      with t ht hb ht' q
    have hu := (he _ q).symm.trans (hb q)
    change step V.label 1 q = (D.C o t).mulVec ''
      step V.label (V.H (arcMap x N o) (arcMap x N (line P t))) q at hu
    rw [ho, arcMap, coord_line ht'] at hu
    have hsv : C * (G t)⁻¹ = (D.C o t)⁻¹ := by
      change C * (D.C o t * C)⁻¹ = _
      rw [Matrix.mul_inv_rev, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hc)]
    rw [hsv, ←mul_one (D.C o t)⁻¹, hs, hu, ←hs, ←hs,
      nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr ht.1)]
  obtain ⟨F, hF⟩ := exists_normalized V x hc (by simpa [h₀] using hstep.self_of_nhds)
  refine ⟨F, hF, ?_⟩
  have ht : Tendsto (fun t => (G t)⁻¹) (𝓝 0) (𝓝 1) := by
    have hv := Complex.analyticAt_iff_eventually_differentiableAt.mpr (hg.mono fun _ hy => hy.differentiableAt)
    simpa [h₀] using (LogDegree.analytic_inverse hv (by simp [h₀])).continuousAt.tendsto
  have hf : F ∘ arc d N =ᶠ[𝓝 0] fun t => LowerGauge.sliceCoordinates V.label 1 (G t)⁻¹ := by
    filter_upwards [hstep, (arc_tendsto d N).eventually hF.flags,
      ht.eventually (LowerGauge.eventually_sliceCoordinates V.label (C := 1) (by simp))]
      with t hu hw hy
    apply LowerGauge.eq_of_lower_step_eq hc hw.1 hy.1 hw.2.1 hy.2.1
    intro q
    rw [hw.2.2, ←hu, hs, hs]
    congr 1
    simpa only [one_mul] using (hy.2.2 q).symm
  intro v hv i j k
  apply mem_algebraicClosure_iff.mp
  apply h.field_of_arc ⟨hF.analytic, hF.line⟩ (algebraicClosure ℚ ℂ) i j _
    (fun i => mem_algebraicClosure_iff.mpr (hv i)) k
  intro l _
  have hh : (fun t => F (arc d N t) i j) =ᶠ[𝓝 0] fun t => LowerGauge.sliceCoordinates V.label 1 (G t)⁻¹ i j :=
    hf.mono fun _ ht => congrArg (fun M => M i j) ht
  rw [arcJet, hh.iteratedDeriv_eq l]
  exact algebraic_chart ha hp hz h₀ hg V.label i j l

open AffineLine ScottMotion in
private theorem filtered_small {U : Variation (AffineLine.model P) r}
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hr : r ≤ 3) (hn : 0 < U.data.p (whole (Space P))) :
    ∃ (B : ℂ → Mat r) (E : Realization U B), ArithmeticRegular P B ∧
      ∀ y q, E.filtration y q = step U.label 1 q := by
  rcases hr.lt_or_eq with hr | rfl
  · obtain ⟨i, j, he⟩ := U.adjacent_of_positive_period hn
    have hij : i ≠ j := by rintro rfl; omega
    have hr' : r = 2 := by omega
    subst r
    obtain ⟨A, D, ha, _, he⟩ := filtered_rank_two_positive hp hn
    exact ⟨A, D, ha, he⟩
  obtain ⟨k, hw, _⟩ := SpinSquare.exists_shift hn
  let W := U.tateShift k
  have hm := W.fullMonodromyLie_three (smooth P) hw (hn.trans_le (U.period_le_shift k _))
    (Classical.arbitrary (Space P))
  have ha := (arithmetic_iff_omissions hp (defaultMark_algebraic P)).mpr (SpinSquare.omits_three W _)
  obtain ⟨A, D, hA, _, he⟩ := ha.filtered hp (HiggsGerm.endVanishing_of_full hm)
  let E : Realization U A := ⟨D.C, D.det, D.equation, D.overlap⟩
  refine ⟨A, E, hA, fun y q => ?_⟩
  have hh := he y (q-k)
  change (D.C y (coord y)).mulVec '' step (TateShift.label U.label k) (U.H y y) (q-k) =
    step (TateShift.label U.label k) 1 (q-k) at hh
  rw [TateShift.steps, TateShift.steps, sub_add_cancel] at hh
  exact hh

open PuncturedLine in
private theorem constant_arc
    (hz : (V.pullback (regular_arcMap x N)).data.p (whole (AffineLine.Space (punctures x N))) = 0)
    {C : Mat r} {F : Vec d → Mat r} (hF : Normalized V x C F) :
    F ∘ arc d N =ᶠ[𝓝 0] fun _ => 1 := by
  let P := punctures x N
  have hn : 0 ∉ P := zero_notMem_punctures x N
  let U := V.pullback (regular_arcMap x N)
  let f := line P ∘ center 0
  have he : arcMap x N (f 0) = x := by simp [f, arcMap, coord_line hn]
  have ht := U.eventually_step_eq_of_period_zero hz ((line_curve P) 0 hn).plot
    (.of_forall fun _ => Set.mem_univ _) (U.covers (f 0))
  filter_upwards [(tendsto_offset 0).eventually ht, (arc_tendsto d N).eventually hF.flags,
    P.finite_toSet.isClosed.isOpen_compl.eventually_mem hn] with t ht hu ht'
  change F (arc d N t) = _
  refine LowerGauge.eq_of_lower_step_eq hF.basis hu.1 (by simp) hu.2.1 (fun _ _ _ => rfl) fun q => ?_
  have h₀ := hF.flags.self_of_nhds.2.2 q
  rw [shift_zero, hF.zero] at h₀
  have hb := ht q
  change step V.label (V.H (arcMap x N (f 0)) (arcMap x N (f (offset 0 t)))) q =
    step V.label (V.H (arcMap x N (f 0)) (arcMap x N (f 0))) q at hb
  rw [he, show f (offset 0 t) = line P t by simp [f], arcMap, coord_line ht'] at hb
  exact (hu.2.2 q).trans (hb.trans h₀.symm)

/-- The arithmetic realization hypothesis can be discharged in all
weights through rank three. -/
theorem algebraic_jets_of_rank_le_three (hr : r ≤ 3) (hp : PrimeChart.ArithmeticProjection.Algebraic p)
    (hx : ∀ i, IsAlgebraic ℚ ((back p x).val i)) :
    ∃ C F, Normalized V x C F ∧
      ∀ v : Vec d, (∀ i, IsAlgebraic ℚ (v i)) → ∀ i j k, IsAlgebraic ℚ (rayJet F v i j k) := by
  obtain ⟨N, _, h⟩ := exists_order V.label p.totalDegree
  let P := punctures x N
  let U := V.pullback (regular_arcMap x N)
  have ha := algebraic_punctures x N hx hp
  rcases (show 0 ≤ U.data.p (whole (AffineLine.Space P)) from Int.natCast_nonneg _).lt_or_eq with hn | hz
  · obtain ⟨A, D, hA, he⟩ := filtered_small ha hr hn
    exact ⟨_, algebraic_ray_jets V x h ha D hA he⟩
  obtain ⟨F, hF⟩ := exists_normalized V x (V.polarized x x (V.covers x)).basis (fun _ => rfl)
  refine ⟨V.H x x, F, hF, fun v hv i j k => mem_algebraicClosure_iff.mp ?_⟩
  apply h.field_of_arc ⟨hF.analytic, hF.line⟩ (algebraicClosure ℚ ℂ) i j _
    (fun i => mem_algebraicClosure_iff.mpr (hv i)) k
  intro l _
  rw [arcJet_eq (G := fun _ => 1) (constant_arc V x hz.symm hF)]
  change iteratedDeriv l (fun _ : ℂ => (1 : Mat r) i j) 0 ∈ algebraicClosure ℚ ℂ
  simp only [iteratedDeriv_const, Matrix.one_apply]
  split_ifs <;> simp

/-- For full Lie monodromy, descent of the unfiltered connection on
one curve suffices. In monodromy dimension at most five, descent
follows from the trace estimates on that curve. -/
theorem algebraic_jets_of_full (R b : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), p.totalDegree ≤ b →
      ∀ (x : (obj p hp).X), (∀ t ∈ punctures x N, IsAlgebraic ℚ t) →
      ∀ (r : ℕ), r ≤ R → ∀ V : Variation (obj p hp).M r, V.FullMonodromyLie (obj p hp).smooth x →
      V.monodromyDimension x ≤ 5 ∨ ArithmeticConnection (V.pullback (regular_arcMap x N)) →
      ∃ C F, Normalized V x C F ∧
        ∀ v : Vec d, (∀ i, IsAlgebraic ℚ (v i)) → ∀ i j k, IsAlgebraic ℚ (rayJet F v i j k) := by
  obtain ⟨N, hN, hu⟩ := uniform_order ((R+R)*(R+R)) b
  refine ⟨N, hN, fun d p hp hb x ha r hr V hf h => ?_⟩
  have ht := hu _ (Nat.mul_le_mul (Nat.add_le_add hr hr) (Nat.add_le_add hr hr))
    (V.frozenPair x).endomorphisms.label _ hb
  let P := punctures x N
  let z := AffineLine.of 0 (zero_notMem_punctures x N)
  let U := V.pullback (regular_arcMap x N)
  have he : arcMap x N z = x := arcMap_zero x N _
  have hl : lieSpace (U.rational_algebraicMonodromy z) = lieSpace (V.rational_algebraicMonodromy x) := by
    have hg := V.monodromy_eq_of_frozenPair (A := LineProduct.base P) (B := obj p hp) (regular_arcMap x N) z
    rw [he] at hg
    exact hg (genericGroup_arc (V.frozenPair x) x ht)
  have hf' : U.FullMonodromyLie (AffineLine.smooth P) z := by
    refine le_antisymm (U.lie_algebraicMonodromy_le (AffineLine.smooth P) z) ?_
    rw [hl, hf]
    have hg := V.pullback_genericGroup_le (A := LineProduct.base P) (B := obj p hp) (regular_arcMap x N) z
    rw [he] at hg
    exact lieSpace_mono _ _ hg
  have hk : ArithmeticConnection U := by
    rcases h with h | h
    · have hm : U.monodromyDimension z ≤ 5 := by rwa [Variation.monodromyDimension, hl]
      let w : PathCover.punctured P := ⟨0, zero_notMem_punctures x N⟩
      exact (ScottMotion.arithmetic_iff_omissions ha (x := w) isAlgebraic_zero).mpr
        (SpinSquare.omits_of_dimension_le_five U w hm)
    exact h
  obtain ⟨A, D, hA, _, he⟩ := hk.filtered ha (HiggsGerm.endVanishing_of_full hf')
  exact ⟨_, algebraic_ray_jets V x (hu _ (by nlinarith) V.label _ hb) ha D hA he⟩

end
end ZilberPink.Coordinates.FlagJets
