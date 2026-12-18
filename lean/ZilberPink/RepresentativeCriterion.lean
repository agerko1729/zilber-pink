import ZilberPink.PatchComparison
import ZilberPink.RepresentativeObstruction
import ZilberPink.TranscendentalDerivative

/-!
# Testing the representative condition on a local patch

A surjective marking derivative realizes the full general
linear group at the center. In rank one it suffices to lift
one nonzero scalar. Conversely a locally constant algebraic
comparison obstructs the condition in nonzero weight wherever
the source admits a full-dimensional immersed plot.
-/

namespace ZilberPink.Coordinates.Variation

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r s d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {Y : Subvariety X}

/-- The whole general linear group gives the local bound. -/
theorem MarkedGraph.representative_of_surjective (q : V.MarkedGraph Y)
    (hY : Chow.DefinedOverAlgebraics M.chow (Y : Set X))
    (hs : Function.Surjective (derivativeAt q.Ψ 0)) : q.Representative 0 := by
  refine ⟨q.identity, Y, le_rfl, hY, q.lands.self_of_nhds,
    {g | g.det ≠ 0}, rational_GL, fun g _ => hs g, ?_⟩
  rw [q.center]
  apply (V.openPatch _ _ q.mem).mono
  intro y hy _
  exact ⟨hy, pointGroup_le _ _ _ rational_GL (torus_invertible _ _ _ (V.polarized _ _ hy).basis)⟩

private theorem surjective_of_entry {T : Vec d →ₗ[ℂ] Mat 1} {u : Vec d} (h : T u 0 0 ≠ 0) :
    Function.Surjective T := by
  intro A
  refine ⟨(A 0 0 / T u 0 0) • u, ?_⟩
  rw [map_smul]
  ext i j
  rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1), Matrix.smul_apply,
    smul_eq_mul, div_mul_cancel₀ _ h]

namespace ArithmeticPatch

variable [IrreducibleSpace X] {x : X} {L : M.ImmersedPlot (whole X) x s}

/-- Generic centers occur arbitrarily close to the origin along
an immersed source. The algebraic obstruction therefore rules
out even the local eventual representative condition. -/
theorem not_hasRepresentatives_of_algebraic_constant (D : V.ArithmeticPatch L)
    (hM : M.StableOverAlgebraics) {Z : Subvariety X}
    (T : M.ImmersedPlot Z x (Order.height Z).toNat) (hr : 0 < r) (hw : V.weight ≠ 0)
    (ha : ∀ i j, IsAlgebraic ℚ (D.c 0 i j)) (hc : ∀ᶠ t in 𝓝 0, D.c t = D.c 0) :
    ¬ D.HasRepresentatives hM Z := by
  intro hrep
  let w := coords (L := L) T
  have hj : M.rep (T.g 0) L.j ≠ 0 := by
    rw [T.center]
    simpa only [L.center] using L.chart.self_of_nhds
  have ht : Tendsto w (𝓝 0) (𝓝 (M.chart L.j x)) := by
    simpa only [Function.comp_apply, T.center] using (T.plot.analytic_chart hj).continuousAt.tendsto
  have hv : Tendsto (L.q ∘ w) (𝓝 0) (𝓝 0) := by
    simpa only [L.origin] using L.analytic.continuousAt.tendsto.comp ht
  obtain ⟨u, ⟨h, hq, hb, he, _, hp⟩, hu, hre, hh⟩ :=
    ((D.frequently_source T hM).and_eventually
      (T.lands.and ((ht.eventually hrep).and (hv.eventually hc.eventually_nhds)))).exists
  obtain ⟨d, C, hC⟩ := Specialization.exists_regular_chart (D.lift (w u))
  have hconst : D.c (L.q (w u)) = D.c 0 := hh.self_of_nhds
  apply D.not_mem_closure_representative_of_algebraic_constant h hq C (hp d C) he hr hw
    (hconst.symm ▸ ha) (hh.mono fun _ h' => h'.trans hconst.symm)
  exact hre h hq (hb.symm ▸ hu) (congrArg (M.chart L.j) hb) he d C (hp d C) hC

variable {W : Variation M 1} (D : W.ArithmeticPatch L) {w : Vec n}
    (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w) (C : Specialization.Chart (D.lift w) d)
    (hp : (D.frameChart h hq).RegularProjection C)
    (he : M.arithmeticClosure {(D.frameChart h hq).base 0} = (Y : Set X))

/-- In rank one with constant comparison, a nonzero derivative
of the moving matrix entry makes the relative marking surjective
on tangent spaces. -/
theorem surjective_of_frame_derivative (hc : ∀ᶠ t in 𝓝 (L.q w), D.c t = D.c (L.q w))
    {u : Vec d} (hu : fderiv ℂ (fun t => FrameTuple.matrix n 1 (C.g t) 0 0) 0 u ≠ 0) :
    Function.Surjective (derivativeAt ((D.frameChart h hq).restrict C hp he).Ψ 0) := by
  let q := (D.frameChart h hq).restrict C hp he
  let p : Vec d → Vec s := q.p
  have h₀ : p 0 = 0 := q.center
  have ha : AnalyticAt ℂ p 0 := q.holomorphic
  have ht : Tendsto (fun v => L.q w + p v) (𝓝 0) (𝓝 (L.q w)) := by
    simpa only [h₀, add_zero] using
      (tendsto_const_nhds (x := L.q w)).add ha.continuousAt.tendsto
  let A := (D.c (L.q w))⁻¹
  let f := fun t => FrameTuple.matrix n 1 (C.g t) 0 0
  have hf : DifferentiableAt ℂ f 0 :=
    ((FrameTuple.analytic_matrix n 1 _ 0 0).comp_of_eq C.analytic C.center).differentiableAt
  have hA : A 0 0 ≠ 0 := by
    rw [← Matrix.det_fin_one A]
    exact isUnit_iff_ne_zero.mp ((D.c (L.q w)).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr h.invertible))
  have hv : (fun t : Vec d => q.Ψ t 0 0) =ᶠ[𝓝 0] fun t => A 0 0 * f t := by
    filter_upwards [ht.eventually hc] with t hct
    change ((D.c (L.q w + p t))⁻¹ * FrameTuple.matrix n 1 (C.g t)) 0 0 = _
    rw [hct, Matrix.mul_apply, Fin.sum_univ_one]
  apply surjective_of_entry (u := u)
  change fderiv ℂ (fun t : Vec d => q.Ψ t 0 0) 0 u ≠ 0
  rw [hv.fderiv_eq, fderiv_const_mul hf]
  exact mul_ne_zero hA hu

/-- In rank one an arithmetic chart over a constant transcendental
matrix supplies the required scalar direction at the center itself. -/
theorem representative_of_transcendental_constant (hY : Chow.DefinedOverAlgebraics M.chow (Y : Set X))
    (hC : C.Regular) (hc : ∀ᶠ t in 𝓝 (L.q w), D.c t = D.c (L.q w))
    (ha : ¬ IsAlgebraic ℚ (D.c (L.q w) 0 0)) :
    ((D.frameChart h hq).restrict C hp he).Representative 0 := by
  have hi : ¬ IsAlgebraic ℚ (FrameTuple.matrix n 1 (D.lift w) 0 0) := by
    simpa only [lift, FrameTuple.matrix_pack] using ha
  obtain ⟨k, hk⟩ := hC.exists_derivative_ne_zero (i := Fin.natAdd n (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)))) hi
  apply MarkedGraph.representative_of_surjective _ hY
  exact D.surjective_of_frame_derivative h hq C hp he hc hk

/-- A locally constant transcendental rank-one comparison works
for every source in an arithmetic model. -/
theorem hasRepresentatives_of_transcendental_constant (hM : M.StableOverAlgebraics)
    (Z : Subvariety X) (hc : ∀ᶠ t in 𝓝 0, D.c t = D.c 0)
    (ha : ¬ IsAlgebraic ℚ (D.c 0 0 0)) : D.HasRepresentatives hM Z := by
  have ht : Tendsto L.q (𝓝 (M.chart L.j x)) (𝓝 0) := by
    simpa only [L.origin] using L.analytic.continuousAt.tendsto
  filter_upwards [ht.eventually hc.eventually_nhds] with w hw h hq
  dsimp only
  intro _ _ he d C hp hC
  have heq : D.c (L.q w) = D.c 0 := hw.self_of_nhds
  apply subset_closure
  exact D.representative_of_transcendental_constant h hq C hp he (hM.envelope_defined Z)
    hC (hw.mono fun _ h' => h'.trans heq.symm) (heq.symm ▸ ha)

/-- A sharp criterion when the weight is nonzero and the patch
is centered on a full-dimensional plot of the source. -/
theorem hasRepresentatives_iff_transcendental_constant (hM : M.StableOverAlgebraics)
    {Z : Subvariety X} (T : M.ImmersedPlot Z x (Order.height Z).toNat) (hw : W.weight ≠ 0)
    (hc : ∀ᶠ t in 𝓝 0, D.c t = D.c 0) :
    D.HasRepresentatives hM Z ↔ ¬ IsAlgebraic ℚ (D.c 0 0 0) := by
  refine ⟨fun hrep ha => ?_, D.hasRepresentatives_of_transcendental_constant hM Z hc⟩
  have hall (i j : Fin 1) : IsAlgebraic ℚ (D.c 0 i j) := by
    rw [Subsingleton.elim i (0 : Fin 1), Subsingleton.elim j (0 : Fin 1)]
    exact ha
  exact D.not_hasRepresentatives_of_algebraic_constant hM T (by decide) hw hall hc hrep

end ArithmeticPatch
end ZilberPink.Coordinates.Variation
