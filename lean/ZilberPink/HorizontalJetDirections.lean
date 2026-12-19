import ZilberPink.HorizontalJetConnection
import ZilberPink.HorizontalJetComponent
import ZilberPink.ZLRows

/-!
# Independent horizontal directions on an uncorrected representative

Gap estimates correct the velocity columns. The representative
itself can stay off the horizontal graph.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


namespace Representative

variable {D} (P : D.Representative I u g y z)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))


include hM hu hy in
theorem corrected_directions {k : ℕ} {Z : ℕ → Subvariety X} {W : ℕ → Matrix (Fin ν) (Fin k) ℂ}
    {s : Fin k → Fin n} (hW : Samples I u g (D.graph ∘ y) W)
    (hb : ∀ᶠ a in (I : Filter ℕ), ∃ B : M.ImmersedPlot (Z a) (y a) k,
      B.GraphBasis L.j D.graph (FrameTuple.baseMatrix n r) s (W a)) :
    ∀ᶠ a in (I : Filter ℕ), ∃ v : Fin k → Vec (Locus.dimension P.N.s),
      LinearIndependent ℂ (fun i => fderiv ℂ (P.chartCoordinates a) 0 (v i)) ∧
      ∀ i, fderiv ℂ (P.jetMap a) 0 (v i) = 0 := by
  obtain ⟨A,B,hA,_,h⟩ := D.polynomial_connection
  let F := fun _ : ℕ => A
  have hlow : LowMatrix I u F := lowMatrix_of_entries hu.2 (fun i j => lowHeight_const hu.2 (hA i j))
  let Q := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix s id
  let π := FrameTuple.baseMatrix n r
  have hi : ∀ᶠ a in (I : Filter ℕ), Q * (π * W a) = 1 := by
    filter_upwards [hb] with a h
    change ((1 : Matrix (Fin n) (Fin n) ℂ) * (π * W a)).submatrix s id = 1
    rw [Matrix.one_mul]
    exact h.choose_spec.one
  have he : ∀ᶠ a in (I : Filter ℕ), systemAt F (D.graph ∘ y) a * W a = 0 := by
    have ht := D.germAnalytic_graph.continuousAt.tendsto.comp hy
    filter_upwards [ht.eventually h,D.near_represents.eventually_of_tendsto hy,D.graph_connection hy,hb] with a h hr hc hB
    have h' : systemAt F (D.graph ∘ y) a = eval (D.graph (y a)) B • D.connectionRows (D.graph (y a)) := (h hr).2
    rw [h',Matrix.smul_mul,hc _ _ _ _ _ hB.choose_spec,smul_zero]
  obtain ⟨T,hT,_,hi⟩ := hW.correct (P := fun _ => π) (Q := fun _ => Q) hu P.close P.gap
    (P.N.low_rows hu.2 hlow) (P.N.sample_rows he) (fun _ _ => moderate_const hu _) (fun _ _ => moderate_const hu _) hi
  have ht := P.limit hu hy
  have hr := D.residue_represents hM hu hy P.close P.gap P.N
  filter_upwards [hi,ht.eventually h,hr,P.N.system.zero,ht.eventually D.near_marking_mul,
    D.marking_differential P.N ht hr,ht.eventually D.marking_analytic.eventually_analyticAt]
    with a hi h hr hn hm hd ha
  let C := P.N.chart a
  obtain ⟨hB,hA⟩ := h (hr.self_of_nhds C.center_mem)
  have hz (i) : (systemAt (P.N.rows F) z a).mulVec ((T a).col i) = 0 :=
    congrArg (fun A : Matrix (Fin (ν+r*r)) (Fin k) ℂ => A.col i) (hT a)
  have hw := fun i => P.N.kernel_rows (hz i)
  choose v hv using fun i => (C.tangent _).mpr (hw i).1
  refine ⟨v,?_,fun i => ?_⟩
  · let R := Locus.selectMap (Fin.castAdd (r*r) : Fin n → Fin ν)
    have he : (fun i => fderiv ℂ (P.chartCoordinates a) 0 (v i)) = (π * T a).col := by
      funext i
      change fderiv ℂ (R ∘ C.c) 0 (v i) = π.mulVec ((T a).col i)
      rw [fderiv_comp _ R.differentiableAt C.analytic.differentiableAt,R.fderiv,ContinuousLinearMap.comp_apply,hv i]
      exact (FrameTuple.mulVec_baseMatrix n r ((T a).col i)).symm
    rwa [he]
  have hker := (hw i).2
  change (A.map (eval (z a))).mulVec ((T a).col i) = 0 at hker
  rw [hA,Matrix.smul_mulVec] at hker
  have hm' : (T a).col i ∈ PrimeChart.zariskiTangent (P.N.prime a) (z a) := by
    change (T a).col i ∈ PrimeChart.zariskiTangent C.prime (z a)
    rw [C.zariskiTangent_eq hn]
    exact ⟨v i,hv i⟩
  have hv' := (hd _ hm').trans ((smul_eq_zero.mp hker).resolve_left hB)
  have he := (framePack r).map_eq_zero_iff.mp hv'
  have h' : ((D.comparisonFrame (z a))⁻¹ * (D.comparisonFrame (z a) * fderiv ℂ D.marking (z a) ((T a).col i))) = 0 := by
    rw [he,mul_zero]
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hm.1)] at h'
  have ha' : DifferentiableAt ℂ D.marking (C.c 0) := by rw [C.center]; exact ha.differentiableAt
  change fderiv ℂ (D.marking ∘ C.c) 0 (v i) = 0
  have he : fderiv ℂ (D.marking ∘ C.c) 0 = (fderiv ℂ D.marking (C.c 0)).comp (fderiv ℂ C.c 0) :=
    fderiv_comp _ ha' C.analytic.differentiableAt
  rw [he,C.center,ContinuousLinearMap.comp_apply,hv i,h']

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
