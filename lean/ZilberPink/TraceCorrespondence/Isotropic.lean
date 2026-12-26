import ZilberPink.TraceCorrespondence.Transfer
import ZilberPink.ArithmeticTraceCurve
import ZilberPink.SpinGraphMeridian
import ZilberPink.EllipticDyadicAdjoint
import ZilberPink.SpinArithFrame

/-!
# Paired monodromy along a moving conic

This refines `PlaneBranch.loops_of_model` and `Branch.paired_powers`.
A single positive power of every loop on the first line lifts to the
simple-root locus of a plane equation. The sixth-power trace identity
holds for every loop pair on this locus based at the chosen marks.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates AffineLine PathCover RiemannCover Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P Q : Finset ℂ}

private theorem powers_of_model {B : ModelObj} {a : B.X → Space P} {b : B.X → Space Q}
    {q : PlaneBranch.Poly}
    (ha : B.M.RegularInCharts (model P) a) (hb : B.M.RegularInCharts (model Q) b)
    (hd : DenseRange a)
    (he : ∀ z, MvPolynomial.eval ![coord (a z), coord (b z)] q = 0 ∧
      MvPolynomial.eval ![coord (a z), coord (b z)] (MvPolynomial.pderiv 1 q) ≠ 0) (z : B.X) :
    ∃ k : ℕ, 0 < k ∧ ∀ g : Loops (planePoint (a z)), ∃ w : Loops (planePoint (b z)), Paired q (g^k) w := by
  let H := (ha.loops z).range
  have hi : H.FiniteIndex := ha.finiteIndex_of_denseRange (A := B) (B := ThreePointOptima.base P) hd (B.M.point z)
  refine ⟨H.index.factorial, Nat.factorial_pos _, fun g => ?_⟩
  obtain ⟨v, rfl⟩ := (planeLoops_bijective (a z)).2 g
  have hp : v^H.index.factorial ∈ H :=
    Subgroup.pow_mem_of_index_ne_zero_of_dvd hi.index_ne_zero _ (fun _ hj hk => Nat.dvd_factorial hj hk)
  obtain ⟨u, hu⟩ := hp
  obtain ⟨t, ht⟩ := Path.Homotopic.Quotient.mk_surjective u.toPath
  change FundamentalGroup.fromPath (.mk t) = u at ht
  subst u
  let γ := (ha.onPath t).map (classicalLine P).symm.continuous
  let δ := (hb.onPath t).map (classicalLine Q).symm.continuous
  refine ⟨.fromPath (.mk δ), γ, δ, ?_, rfl, fun r => he (B.M.value (t r))⟩
  change planeLoops (a z) (ha.loops z (FundamentalGroup.fromPath (.mk t))) = _
  rw [hu, map_pow]

private theorem sixth_trace {U : Mat 3} {T : Mat 2} {c : ℂ}
    (hc : c^6 = 1) (he : U = c • sym T) (hd : T.det^2 = 1) :
    (U^6).trace = (T^6).trace^2 - 1 := by
  let f : Mat 2 →* Mat 3 := ⟨⟨sym, sym_one⟩, sym_mul⟩
  have ht (M : Mat 2) : (sym M).trace = M.trace^2 - M.det := by
    simp [sym, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_three, det_fin_two]
    ring
  rw [he, smul_pow, hc, one_smul, ← show sym (T^6) = (sym T)^6 from map_pow f T 6, ht, det_pow,
    show T.det^6 = (T.det^2)^3 by ring, hd, one_pow]

private theorem trace_of_return {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (R : Realization V A) (ha : AnalyticOnNhd ℂ A (punctured P)) {x : punctured P} {U : Mat r}
    (hu : U.det ≠ 0) (g : Loops x) :
    (V.loopMatrices (classicalLine P) x g).trace = (returnRep ha x hu g).trace := by
  rw [← ScottMotion.betti R ha g]
  exact (returnRep_trace ha x (ConjugateReturn.initial_det x R) g).trans (returnRep_trace ha x hu g).symm

variable {A : ℂ → Mat 3} {B : ℂ → Mat 2} {V : Variation (model P) 3} {W : Variation (model Q) 2}

theorem Branch.joint_loops (J : Branch P Q A B) (R : Realization V A) (S : Realization W B) :
    ∃ (x : punctured P) (y : punctured Q) (q : PlaneBranch.Poly) (n : ℕ), 0 < n ∧
      (∀ g : Loops x, ∃ w : Loops y, Paired q (g^n) w) ∧
      ∀ (g : Loops x) (w : Loops y), Paired q g w →
        (V.loopMatrices (classicalLine P) x (g^6)).trace =
          (W.loopMatrices (classicalLine Q) y (w^6)).trace^2 - 1 := by
  obtain ⟨q, D, a, b, ha, hb, hd, he, hq, hvisit⟩ := PlaneBranch.exists_model J.hx J.hy J.hf J.hp J.eqn
  let G := fun t => J.G (J.x+t)
  let H := J.H ∘ J.f
  let u := fun t => tau (H t)
  have hc : Continuous (fun t : ℂ => J.x+t) := continuous_const.add continuous_id
  have hx : Tendsto (fun t : ℂ => J.x+t) (𝓝 0) (𝓝 J.x) := by simpa using hc.tendsto 0
  have hG : AnalyticAt ℂ G 0 := (analytic_of_linear J.linearG).comp_of_eq
    (analyticAt_const.add analyticAt_id) (add_zero J.x)
  have hH : AnalyticAt ℂ H 0 := (analytic_of_linear J.linearH).comp J.hf
  have hT := LogDegree.analytic_entry (LogDegree.analytic_inverse hH J.detH)
  have ht : AnalyticAt ℂ u 0 := (hT 0 0).div (hT 1 0) J.denom
  have hp : ∀ᶠ t in 𝓝 (0:ℂ), (G t).det ≠ 0 ∧ (H t).det ≠ 0 ∧ ((H t)⁻¹) 1 0 ≠ 0 ∧ Related J.j (G t) (H t) := by
    have hg : ContinuousAt (fun t => (G t).det) 0 := continuous_id.matrix_det.continuousAt.comp hG.continuousAt
    have hh : ContinuousAt (fun t => (H t).det) 0 := continuous_id.matrix_det.continuousAt.comp hH.continuousAt
    exact (hg.eventually_ne (by simpa [G] using J.detG)).and ((hh.eventually_ne J.detH).and
      (((hT 1 0).continuousAt.eventually_ne J.denom).and J.relation))
  have hl := (hx.eventually J.linearG.eventually_nhds).and (J.hf.continuousAt.eventually J.linearH.eventually_nhds)
  have hm := ht.eventually_analyticAt.and (ht.deriv.continuousAt.eventually_ne J.moving)
  obtain ⟨t, ⟨z, hx', hy'⟩, ⟨h₁, h₂⟩, ⟨ht', hm⟩, hft, hqt, hr⟩ :=
    (hvisit.and_eventually (hl.and (hm.and (J.hf.eventually_analyticAt.and
      (hq.eventually_nhds.and hp.eventually_nhds))))).exists
  let x := planePoint (a z)
  let y := planePoint (b z)
  change x.val = J.x+t at hx'
  change y.val = J.f t at hy'
  rw [← hx'] at h₁
  rw [← hy'] at h₂
  have hu : (J.G x.val).det ≠ 0 := by rw [hx']; exact hr.self_of_nhds.1
  have hv : (J.H y.val).det ≠ 0 := by rw [hy']; exact hr.self_of_nhds.2.1
  have hminus : Tendsto (fun s : ℂ => s-J.x) (𝓝 x.val) (𝓝 t) := by
    simpa [hx'] using (continuous_id.sub continuous_const : Continuous (fun s : ℂ => s-J.x)).tendsto x.val
  have hplus : Tendsto (fun s : ℂ => J.x+s) (𝓝 t) (𝓝 x.val) := by rw [hx']; exact hc.tendsto _
  let F := fun s => J.f (s-J.x)
  have hF : PlaneBranch.Branch q x.val y.val F := by
    refine ⟨hft.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp [hx']), by simp [F, hx', hy'], ?_⟩
    filter_upwards [hminus.eventually hqt] with s hs
    simpa [F] using hs
  have hh : ∀ᶠ s in 𝓝 x.val, Related J.j (J.G s) (J.H (F s)) := by
    filter_upwards [hminus.eventually hr] with s hs
    simpa [G, H, F] using hs.2.2.2
  obtain ⟨n, hn, hpow⟩ := powers_of_model ha hb hd he z
  refine ⟨x, y, q, n, hn, hpow, ?_⟩
  rintro g w ⟨γ, δ, rfl, rfl, hpath⟩
  obtain ⟨L, hL, hnear⟩ := PlaneBranch.continuation (continuous_subtype_val.comp γ.continuous)
    (continuous_subtype_val.comp δ.continuous) (fun r => (hpath r).1) (fun r => (hpath r).2)
  have h₀ : PlaneBranch.Branch q x.val y.val (L 0) := by simpa only [Function.comp_apply, Path.source] using hL 0
  have h₃ : PlaneBranch.Branch q x.val y.val (L 1) := by simpa only [Function.comp_apply, Path.target] using hL 1
  have hA : AnalyticOnNhd ℂ A (punctured P) := fun _ h => R.analytic_connection h
  have hB : AnalyticOnNhd ℂ B (punctured Q) := fun _ h => S.analytic_connection h
  let U := returnMatrix A γ (J.G x.val)
  let T := returnMatrix B δ (J.H y.val)
  have hu' : U.det^2 = 1 := FlatForm.return_det_sq hA (FlatForm.horizontal R) (FlatForm.form_det R x.property) hu γ
  have hv' : T.det^2 = 1 := FlatForm.return_det_sq hB (FlatForm.horizontal S) (FlatForm.form_det S y.property) hv δ
  have hv'' : T.det ≠ 0 := by intro h; simp [h] at hv'
  have hf := related_return hA hB γ δ L (fun r => ⟨(hL r).analytic, (hL r).value, hnear r⟩)
    (h₀.unique hF (he z).2) (h₃.unique hF (he z).2) h₁ h₂ hu hv hv'' hh
  have hk : ∀ᶠ s in 𝓝 t, Related J.j (G s) (H s) ∧ Related J.j (G s*U) (H s*T) ∧
      ((H s)⁻¹) 1 0 ≠ 0 ∧ (G s).det ≠ 0 := by
    filter_upwards [hr, hplus.eventually hf] with s hs hf
    exact ⟨hs.2.2.2, by simpa [F,G,H,U,T] using hf, hs.2.2.1, hs.1⟩
  obtain ⟨c, hc, hret⟩ := scalar_return ht' hm hk hu' hv'
  rw [trace_of_return R hA hu, trace_of_return S hB hv, map_pow, map_pow, returnRep_loop, returnRep_loop]
  exact sixth_trace hc hret hv'

theorem joint_loops_of_isotropic {i : Space P} (hq : Isotropic (V.Q i)) (hp : 0 < V.data.p (whole (Space P))) :
    ∃ (x : punctured P) (y : punctured Legendre.twice) (q : PlaneBranch.Poly) (n : ℕ), 0 < n ∧
      (∀ g : Loops x, ∃ w : Loops y, Paired q (g^n) w) ∧
      ∀ (g : Loops x) (w : Loops y), Paired q g w →
        (V.loopMatrices (classicalLine P) x (g^6)).trace =
          (Legendre.usual.variation.loopMatrices (classicalLine Legendre.twice) y (w^6)).trace^2 - 1 := by
  obtain ⟨m, hw, hs⟩ := exists_shift hp
  let V' := V.tateShift m
  have hb := V.polarized i i (V.covers i)
  obtain ⟨e, he⟩ := hq.coordinates hb.symmetric_three hb.nondegenerate
  obtain ⟨A, C, _, _, hC⟩ := V'.exists_regular_realization
  obtain ⟨B, S, _, _, hS⟩ := Legendre.usual.variation.exists_regular_realization
  obtain ⟨J⟩ := exists_branch (C := C) (S := S) hC hS hw hs (hp.trans_le (V.period_le_shift m _)) he
  obtain ⟨x, y, q, n, hn, hh, hj⟩ := J.joint_loops C S
  refine ⟨x, y, q, n, hn, hh, fun g w h => ?_⟩
  rw [← hj g w h]
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (g^6).toPath
  change FundamentalGroup.fromPath (.mk γ) = g^6 at hγ
  rw [← hγ]
  exact Legendre.EllipticMotion.same_loops (V := V) (W := V') rfl _ (γ.map (classicalLine P).continuous)

end
end ZilberPink.Fuchsian.SpinSquare

/-!
## Dyadic trace orbits for isotropic ternary systems

The comparison uses a correspondence with the Legendre line.
There is no integrality condition on the split coordinates.
-/

namespace ZilberPink.Fuchsian.SpinSquare
open Coordinates AffineLine PathCover RiemannCover Arithmetic FilteredLine
noncomputable section
variable {P : Finset ℂ} {V : Variation (model P) 3} {z : Space P}

/-- All automorphisms of ℂ preserving the marked line are allowed. -/
theorem complex_orbit_of_isotropic (x : Space P) (hq : Isotropic (V.Q z)) :
    (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).Finite := by
  by_cases hpos : 0 < V.data.p (whole (Space P))
  · obtain ⟨a,b,q,n,hn,hu,ht⟩ := joint_loops_of_isotropic hq hpos
    let W := Legendre.usual.variation
    have hQ : ∀ t ∈ Legendre.twice, IsAlgebraic ℚ t := algebraic_zero_one
    let y := ScottMotion.defaultMark Legendre.twice
    have hy : IsAlgebraic ℚ y.val := ScottMotion.defaultMark_algebraic _
    have h := (stable_character_iff W y hQ hy).mpr
      (finite_traceOrbit_rank_two (x:=mark y) hy W)
    have hW := stable_character_change W h hQ hy b
    let ψ := fun c : Completed b => character W b (c^6)^2 - 1
    have hc : Continuous ψ := (((continuous_character W b).comp (continuous_pow 6)).pow 2).sub continuous_const
    have hψ : Stable ψ := by
      filter_upwards [hW] with g hg σ he c
      simp only [ψ,←map_pow,hg σ he]
    obtain ⟨s,hs⟩ := hψ.fixed_numbers
    refine complex_of_pairs V x q hn (k := 6) (by decide) hc s hs hu ?_
    obtain ⟨f⟩ := padic_complex_embedding 2
    intro g w hw
    apply f.injective
    simp only [ψ,←map_pow (Trace.eta _),map_sub,map_pow f,map_one,character_eta]
    exact ht g w hw
  have he : V.data.p (whole (Space P)) = 0 :=
    le_antisymm (le_of_not_gt hpos) (Int.natCast_nonneg _)
  exact V.finite_dyadic_of_finite_monodromy (smooth P) (continuous_complexAction x)
    (V.finite_monodromy_of_period_zero (smooth P) he x)


/-- A single finite extension of the marked field fixes every isotropic
ternary character, even when the punctures are transcendental. -/
theorem uniform_complex_isotropic (x : Space P) :
    ∃ F : IntermediateField (markField (planePoint x)) ℂ, FiniteDimensional (markField (planePoint x)) F ∧
      let H := fixesField (planePoint x) F
      H.FiniteIndex ∧ ∀ (W : Variation (model P) 3) (u : Space P), Isotropic (W.Q u) →
        (∀ σ ∈ H, ∀ a, matrixTrace (W.dyadicPi x) (complexAction x σ a) = matrixTrace (W.dyadicPi x) a) ∧
        (traceOrbit (complexAction x) (matrixTrace (W.dyadicPi x))).ncard ≤ H.index := by
  obtain ⟨F,hF,hi,h⟩ := uniform_complex_field x 3
  exact ⟨F,hF,hi,fun W _ hq => h 3 le_rfl W (complex_orbit_of_isotropic x hq)⟩

variable (hp : ∀ t ∈ P, IsAlgebraic ℚ t) {x : Space P} (hx : IsAlgebraic ℚ (planePoint x).val)

theorem finite_traceOrbit_of_isotropic (hq : Isotropic (V.Q z)) :
    (traceOrbit (AffineLine.galoisAction hp hx) (matrixTrace (V.dyadicPi x))).Finite :=
  finite_of_complex x _ (complex_orbit_of_isotropic x hq) hp hx

/-- One finite normal extension works for every rationally isotropic
ternary polarization on the fixed marked punctured line. -/
theorem uniform_isotropic_field :
    ∃ E : IntermediateField ℚ Kbar, FiniteDimensional ℚ E ∧ Normal ℚ E ∧
      E.fixingSubgroup ≤ galoisGroup (planePoint x) ∧
      let H := E.fixingSubgroup.comap (galoisGroup (planePoint x)).subtype
      H.FiniteIndex ∧ ∀ (W : Variation (model P) 3) (u : Space P), Isotropic (W.Q u) →
        (∀ g ∈ H, ∀ a, matrixTrace (W.dyadicPi x) (AffineLine.galoisAction hp hx g a) =
          matrixTrace (W.dyadicPi x) a) ∧
        (traceOrbit (AffineLine.galoisAction hp hx) (matrixTrace (W.dyadicPi x))).ncard ≤ H.index := by
  haveI := compactSpace_galoisGroup hp hx
  let G := galoisGroup (planePoint x)
  let α := AffineLine.galoisAction hp hx
  have ha := AffineLine.galoisAction_apply_continuous hp hx
  obtain ⟨E,he,hn,hsub,hf,hk⟩ := ProjectiveModel.exists_trace_field α ha (smooth P)
    (AffineLine.galoisAction_continuous hp hx) G.subtype Subtype.val_injective continuous_subtype_val
    (isOpen_galoisGroup hp hx).isOpenMap_subtype_val 3
  rw [Subgroup.range_subtype] at hsub
  refine ⟨E,he,hn,hsub,hf,fun W u hq => ?_⟩
  haveI := hf
  have ht := finite_traceOrbit_of_isotropic hp hx hq
  let H := E.fixingSubgroup.comap G.subtype
  have hfix (g) (hg : g ∈ H) := W.traceKernel_fixes (smooth P) α ha le_rfl ht (hk hg)
  exact ⟨hfix,(finite_trace_of_fixed α _ H hfix).2⟩

theorem both_of_isotropic (D : V.MonodromySplit (smooth P) x) (hq : Isotropic (V.Q z)) :
    HasAdjoint hp hx D ∧ ∃ T, Presents D D.moving.variation.label T ∧ Defined P T := by
  have ha : ArithmeticConnection V :=
    (ScottMotion.arithmetic_iff_omissions hp (ScottMotion.defaultMark_algebraic P)).mpr (omits_three V _)
  exact ⟨hasAdjoint_of_finiteTrace hp hx D (finite_traceOrbit_of_isotropic hp hx hq),ha.presentation hp D⟩

end
end ZilberPink.Fuchsian.SpinSquare
