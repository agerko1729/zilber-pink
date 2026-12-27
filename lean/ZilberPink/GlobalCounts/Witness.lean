import ZilberPink.CompactCounts.Incidence
import ZilberPink.GlobalCounts.Gap

/-!
# Joint incidence with auxiliary parameters

The normalized flag graph retains the parameter tuple. Field derivations
fixing the tuple and finitely many constants also fix the operator that
preserves the filtration. The tangent bound then accounts for the flags
without a second contribution from the operator. Comparing with the
lower bound on the lifted graph gives the source defect inequality.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.MultiGraph

open GradeProjection EndHodge ArithmeticDerivation Set Filter Matrix Module
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

abbrev affine (n : ℕ) := AffinePrincipal.obj (PeriodAffine.unit n) one_ne_zero
abbrev base (B : ModelObj) (n : ℕ) := B.product (affine n)
abbrev space (B : ModelObj) (n r : ℕ) := SolutionGraph.space (base B n) r

variable {B : ModelObj} {r n d q p : ℕ} {w : ℤ} {a : Fin r → ℤ}
  {K : Vec d → (space B n r).X} {Z : Subvariety (space B n r).X}
  {N : Submodule ℂ (Mat r)} {C : Mat r}

def project (y : (space B n r).X) : B.X := y.fst.fst
def param (y : (space B n r).X) : Vec n := AffinePrincipal.vec _ y.fst.snd

theorem regular (B : ModelObj) (n r : ℕ) : (space B n r).M.RegularInCharts B.M project :=
  (B.M.regular_fst (affine n).M).comp (SolutionGraph.regular (base B n) r)

open SolutionGraph (matrix)

private def coordinates (w : ℤ) (a : Fin r → ℤ) (C : Mat r) (y : (space B n r).X) :=
  Fin.append (param y) (SolutionGraph.coordinates w a C y)

private theorem coordinates_regular (B : ModelObj) (n : ℕ) (w : ℤ) (a : Fin r → ℤ) (C : Mat r) (i) :
    Scalar (space B n r) (fun y => coordinates w a C y i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [coordinates, Fin.append_left]
    exact (AffinePrincipal.sliceCoord_regular _ one_ne_zero j).comp
      ((B.M.regular_snd (affine n).M).comp (SolutionGraph.regular (base B n) r))
  simp only [coordinates, Fin.append_right]
  exact SolutionGraph.coordinates_regular (base B n) w a C j

private theorem normalized_injOn (B : ModelObj) (n : ℕ) (w : ℤ) (a : Fin r → ℤ) (C : Mat r) (hc : C.det ≠ 0) :
    InjOn (fun y : (space B n r).X => (project y, coordinates w a C y))
      {y | SolutionGraph.Normalized a C (matrix y)} := by
  intro x hx y hy he
  have h : coordinates w a C x = coordinates w a C y := congrArg Prod.snd he
  apply SolutionGraph.normalized_injOn (base B n) w a C hc hx hy
  refine Prod.ext (ProjectiveModel.Product.ext (congrArg Prod.fst he) ?_) ?_
  · apply AffinePrincipal.vec_injective
    simpa only [coordinates, param, HodgeSum.left_append] using congrArg HodgeSum.left h
  simpa only [coordinates, HodgeSum.right_append] using congrArg HodgeSum.right h

/-- Near the origin all field derivations killing the parameters and finitely
many fixed complex numbers also kill the matrix entries. -/
def Controlled {l : ℕ} (u : Vec d → Vec n) (E : Vec d → Mat l) : Prop :=
  ∃ A : Set ℂ, A.Finite ∧ ∀ᶠ t in 𝓝 0, ∀ δ : ArithmeticDerivation,
    δ ∈ fixing A → (∀ i, δ (u t i) = 0) → δ.mat (E t) = 0

private theorem chart_bound (hc : C.det ≠ 0) {y : (space B n r).X}
    (hn : SolutionGraph.Normalized a C (matrix y)) {H : Mat r} (hh : H.det ≠ 0)
    (he : ∀ j, step a (matrix y) j = step a H j) {A : Set ℂ} {E : Mat (r * r)}
    (hA : FlagGerm.constants C (unpackEquiv r).symm.toLinearMap ⊆ A)
    (hD : FlagGerm.coefficients N ⊆ A)
    (hfix : ∀ δ : ArithmeticDerivation, δ ∈ fixing A → (∀ i, δ (param y i) = 0) → δ.mat E = 0)
    (hN : Normalizes N (grade w a H)) (hP : Preserves E a H)
    (hd : grade w a H - grade w a C ∈ N) :
    finrank ℂ (directions A (coordinates w a C y)) ≤ finrank ℂ (directions A (param y)) +
      finrank ℂ (GradeProjection.tangent N a (grade w a H) E) := by
  have ht : IsUnit (matrix y).det := isUnit_iff_ne_zero.mpr (SolutionGraph.unit y)
  let R := (matrix y)⁻¹ * C
  have hr : R.det ≠ 0 := by
    rw [show R = (matrix y)⁻¹ * C from rfl, det_mul]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ ht).ne_zero hc
  have hs : C * R⁻¹ = matrix y := by
    rw [show R = (matrix y)⁻¹ * C from rfl, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ ht,
      mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hc)]
  refine (append_bound _ _ _).trans (Nat.add_le_add_left ?_ _)
  have hmono (v : Vec (r * r)) : directions (A ∪ range (param y)) v ≤ directions (A ∪ range (pack E)) v := by
    rintro _ ⟨δ, hδ, rfl⟩
    have h₁ : δ ∈ fixing A := fun z hz => hδ z (.inl hz)
    have h₂ := hfix δ h₁ (fun i => hδ _ (.inr (mem_range_self i)))
    refine ⟨δ, ?_, rfl⟩
    rintro z (hz | ⟨i, rfl⟩)
    · exact h₁ z hz
    exact congrFun (congrFun h₂ _) _
  refine (Submodule.finrank_mono (hmono _)).trans ?_
  change finrank ℂ (directions (A ∪ range (pack E))
    ((unpackEquiv r).symm.toLinearMap (grade w a (matrix y) - grade w a C))) ≤ _
  rw [← hs]
  exact directions_le hc hh hr (hn.reverse hc (SolutionGraph.unit y)) (by rw [hs]; exact fun l => (he l).symm)
    (hA.trans subset_union_left) (hD.trans subset_union_left) hN subset_union_right hP hd

theorem complex_upper (hk : (space B n r).M.Plot K) (hz : Locus (B := space B n r) K Z)
    (hc : C.det ≠ 0) (hn : ∀ y ∈ (Z : Set (space B n r).X), SolutionGraph.Normalized a C (matrix y))
    {E : Vec d → Mat (r * r)} (hfix : Controlled (param ∘ K) E)
    (hdep : DimAtMost (𝓝 0) (param ∘ K) q)
    (hm : ∀ᶠ t in 𝓝 0, ∃ H : Mat r, H.det ≠ 0 ∧
      (∀ j, step a (matrix (K t)) j = step a H j) ∧ Normalizes N (grade w a H) ∧
      Preserves (E t) a H ∧ grade w a H - grade w a C ∈ N ∧
      finrank ℂ (GradeProjection.tangent N a (grade w a H) (E t)) ≤ p) :
    sdim Z ≤ sdim ((regular B n r).imageClosure Z) + (q + p : ℕ) := by
  obtain ⟨A, hA, hr⟩ := hdep.exists_constants
  obtain ⟨F, hF, hf⟩ := hfix
  let D := (A ∪ F) ∪ (FlagGerm.constants C (unpackEquiv r).symm.toLinearMap ∪ FlagGerm.coefficients N)
  have hD : D.Finite := (hA.union hF).union ((FlagGerm.finite_constants _ _).union (FlagGerm.finite_coefficients _))
  let z := coordinates w a C ∘ K
  have ha : AnalyticAt ℂ z 0 := analyticAt_pi_iff.mpr fun i => (coordinates_regular B n w a C i).analytic hk
  have h : ∀ᶠ t in 𝓝 0, finrank ℂ (directions D (z t)) ≤ q + p := by
    filter_upwards [hr, hf, hm, hz.lands] with t hr hf hm ht
    obtain ⟨H, hh, he, hn', hP, hd, hp⟩ := hm
    have h₁ := chart_bound (A := D) hc (hn _ ht) hh he
      (subset_union_left.trans subset_union_right) (subset_union_right.trans subset_union_right)
      (fun δ hδ => hf δ (fun c hc => hδ c (.inl (.inr hc)))) hn' hP hd
    have h₂ := Submodule.finrank_mono (directions_anti (show A ⊆ D from subset_union_left.trans subset_union_left)
      (param (K t)))
    exact h₁.trans (add_le_add (h₂.trans hr) hp)
  obtain ⟨U, hu, b, hb⟩ := DimAtMost.of_directions ha hD h
  let V := U ∩ K ⁻¹' (Z : Set (space B n r).X)
  have hV : V ∈ 𝓝 0 := inter_mem hu hz.lands
  have he : closure (K '' V) = (Z : Set (space B n r).X) :=
    (closure_minimal (image_subset_iff.mpr inter_subset_right) Z.isClosed).antisymm
      (hz.minimal _ isClosed_closure (Filter.mem_of_superset hV fun _ ht => subset_closure ⟨_, ht, rfl⟩))
  apply sdim_le_add_of_dependent (b := b) (regular B n r) (coordinates_regular B n w a C)
    ((normalized_injOn B n w a C hc).mono hn) he
  intro J hJ
  obtain ⟨f, hf, hd, hv, hf'⟩ := hb J hJ
  refine ⟨f, hf, hd, hv, ?_⟩
  rintro ⟨_, t, ht, rfl⟩
  exact hf' ⟨t, ht.1⟩

variable {V : Variation B.M r} {E : Vec d → Mat (r * r)}
  {W : Subvariety B.X} {g : Vec d → B.X} {u : Vec d → Vec n} {j : Fin B.n}

private theorem flag_cost {m : ℕ} {s : ℤ} (hk : (space B n r).M.Plot K) (hI : Immersive (B := space B n r) K)
    (hf : FlagLift (V.pullback (regular B n r)) matrix K)
    (hn : ∀ᶠ t in 𝓝 0, SolutionGraph.Normalized V.label
      (V.H (project (K 0)) (project (K 0))) (matrix (K t)))
    (hw : Locus (project ∘ K) W) (hE : ContinuousAt E 0)
    (he : ∃ T : GradingProjector.LieWitness V.weight V.label (V.Q (project (K 0)))
      (V.H (project (K 0)) (project (K 0))) m s, E 0 = T.P.val)
    (hp : ∀ᶠ t in 𝓝 0, Preserves (E t) V.label (V.H (project (K 0)) (project (K t))))
    (hfix : Controlled (param ∘ K) E) (hdep : DimAtMost (𝓝 0) (param ∘ K) q) :
    (d : ℤ) + V.data.e W ≤ (q : ℤ) + s := by
  obtain ⟨Z, hz⟩ := exists_locus (B := space B n r) hk
  have hs := hz.minimal _ (SolutionGraph.normalized_closed (base B n) _ _) hn
  obtain ⟨Q⟩ := B.exists_smoothPiece W
  obtain ⟨y, _⟩ := (whole Q.B.X).isIrreducible.1
  let g := project ∘ K
  let x := g 0
  let H := fun t => V.H x (g t)
  let D := fun t => grade V.weight V.label (H t)
  let F := parabolicSpace V.label (H 0)
  have hg : B.M.Plot g := (regular B n r).preservesPlots hk
  have hd : ContinuousAt D 0 := continuousAt_pi.mpr fun l => continuousAt_pi.mpr fun j =>
    (V.grade_analyticAt hg (V.covers x) l j).continuousAt
  have hu := hg.eventually_of_near (V.openPatch _ _ (V.covers x))
  obtain ⟨N, hN⟩ := plot_moving_loss V hg hw Q y
  let p := finrank ℂ (GradeProjection.tangent N V.label (D 0) (E 0))
  have hT := tangent_le N V.label hd.tendsto hE.tendsto
  have hb := (V.polarized x x (V.covers x)).basis
  have h₁ : sdim Z ≤ sdim W + (q + p : ℕ) := by
    rw [← (hz.image (regular B n r)).unique hw]
    apply complex_upper (w := V.weight) (N := N) hk hz hb hs hfix hdep
    filter_upwards [hu, hf, hN, hp, hT] with t ht hf hN hp hr
    exact ⟨H t, (V.polarized x _ ht).basis, hf, hN.2.1, hp, hN.1, hr⟩
  obtain ⟨T, he⟩ := he
  let L := V.pointLieSpace x ⊔ T.L
  have h₂ : (p : ℤ) ≤ Filtered.rank F (L ⊓ N) := by
    have hG : grade V.weight V.label (V.H x x) ∈ fixedSpace T.P.val := by
      rw [fixedSpace_eq T.P]
      exact T.contains
    have hn : Normalizes (fixedSpace T.P.val) (grade V.weight V.label (V.H x x)) := by
      rw [fixedSpace_eq T.P]
      exact T.closed _ T.contains
    have ht := tangent_rank hb N (T.P.mul_eq T.P) hG hn
    rw [fixedSpace_eq T.P] at ht
    unfold p
    rw [he]
    exact ht.trans (Filtered.rank_mono F (inf_le_inf_right N le_sup_right))
  have h₃ : Filtered.rank F (L ⊓ N) + V.data.a W ≤
      (V.pullback Q.regular).monodromyOrbitRank y + Filtered.rank F L :=
    hN.self_of_nhds.2.2 (V.covers x) L le_sup_left
  have hc : Filtered.rank F L ≤ s := GradingProjector.gap_rank T
  have h₄ := lift_bound (V := V) (regular B n r) (SolutionGraph.regular_matrix (base B n) r)
    SolutionGraph.unit hk hI hf hz hw Q y
  change (d : ℤ) + (V.data.a W - sdim W) ≤ (q : ℤ) + s
  omega

private def joint (g : Vec d → B.X) (u : Vec d → Vec n) (t : Vec d) : (base B n).X :=
  ⟨g t, PeriodAffine.into (u t)⟩

private theorem joint_immersive (hg : B.M.Plot g) (hu : AnalyticAt ℂ u 0) (hj : B.M.rep (g 0) j ≠ 0)
    (hd : Function.Injective (fderiv ℂ (fun t => (B.M.chart j (g t), u t)) 0)) :
    let k := joint (B := B) g u
    (base B n).M.Plot k ∧ Immersive (B := base B n) k := by
  intro k
  let j₀ : Fin (n + 1) := 0
  let l := Segre.index j j₀
  let M := (affine n).M
  let F : Vec d → Vec (B.n * (n + 1)) := (base B n).M.chart l ∘ k
  have h := hg.eventually_of_near (B.M.near_of_isOpen (B.M.isOpen_chartDomain j) hj)
  have h₀ (t) : M.rep (k t).snd j₀ ≠ 0 := AffinePrincipal.nonzero _ _
  have hl : ∀ᶠ t in 𝓝 0, (base B n).M.rep (k t) l ≠ 0 :=
    h.mono fun t ht => (B.M.segre_nonzero_iff M).mpr ⟨ht, h₀ t⟩
  have he (t) : M.chart j₀ (k t).snd = Fin.cons 1 (u t) := PeriodAffine.chart_into _
  have hs : AnalyticAt ℂ (fun t => M.chart j₀ (k t).snd) 0 := by
    simp_rw [he]
    refine analyticAt_pi_iff.mpr fun i => Fin.cases ?_ (fun m => ?_) i
    · simpa only [Fin.cons_zero] using (analyticAt_const : AnalyticAt ℂ (fun _ : Vec d => (1 : ℂ)) 0)
    simpa only [Fin.cons_succ] using analyticAt_pi_iff.mp hu m
  have hf : AnalyticAt ℂ F 0 := (Segre.analyticAt_tensor (hg.analytic_chart hj) hs).congr
    (.of_forall fun t => (B.M.segre_chart M (k t) j j₀).symm)
  refine ⟨⟨l, hl, hf⟩, l, hl.self_of_nhds, ?_⟩
  let C : Vec (B.n * (n + 1)) → Vec B.n × Vec n :=
    fun v => (Segre.col j₀ v, Fin.tail (Segre.row j v))
  have hc : AnalyticAt ℂ C (F 0) :=
    (Segre.analyticAt_restrict (fun i => Segre.index i j₀) _).prod
      (Segre.analyticAt_restrict (fun i : Fin n => Segre.index j i.succ) _)
  have hrec : C ∘ F =ᶠ[𝓝 0] fun t => (B.M.chart j (g t), u t) := by
    filter_upwards [h] with t ht
    refine Prod.ext (B.M.segre_chart_col M (h₀ t)) ?_
    have hr : Segre.row j (F t) = Fin.cons 1 (u t) :=
      (B.M.segre_chart_row M (u := k t) (j := j₀) ht).trans (he t)
    change Fin.tail (Segre.row j (F t)) = u t
    rw [hr, Fin.tail_cons]
  rw [← hrec.fderiv_eq, fderiv_comp 0 hc.differentiableAt hf.differentiableAt] at hd
  exact fun _ _ h => hd (congrArg (fderiv ℂ C (F 0)) h)

theorem Controlled.const {l : ℕ} (C : Mat l) : Controlled u (fun _ => C) := by
  refine ⟨range (pack C), finite_range _, .of_forall fun _ δ hδ _ => ?_⟩
  ext i j
  exact hδ _ ⟨Segre.index i j, pack_index C i j⟩

theorem Controlled.mul {l : ℕ} {P T : Vec d → Mat l} (hP : Controlled u P) (hT : Controlled u T) :
    Controlled u (fun t => P t * T t) := by
  obtain ⟨A, hA, ha⟩ := hP
  obtain ⟨B, hB, hb⟩ := hT
  refine ⟨A ∪ B, hA.union hB, ?_⟩
  filter_upwards [ha, hb] with t ha hb δ hδ hu
  rw [δ.mat_mul, ha δ (fun c hc => hδ c (.inl hc)) hu, hb δ (fun c hc => hδ c (.inr hc)) hu]
  simp

/-- The bound uses the algebraic dimension of the full parameter tuple.
The operator only has to equal the full projector at the center. -/
theorem center_cost_of_witness {m : ℕ} {s : ℤ} (hg : B.M.Plot g) (hu : AnalyticAt ℂ u 0) (hE : ContinuousAt E 0)
    (hw : Locus (B := B) g W)
    (he : ∃ T : GradingProjector.LieWitness V.weight V.label (V.Q (g 0)) (V.H (g 0) (g 0)) m s,
      E 0 = T.P.val)
    (hp : ∀ᶠ t in 𝓝 0, Preserves (E t) V.label (V.H (g 0) (g t)))
    (hfix : Controlled u E) (hdep : DimAtMost (𝓝 0) u q) (hj : B.M.rep (g 0) j ≠ 0)
    (hd : Function.Injective (fderiv ℂ (fun t => (B.M.chart j (g t), u t)) 0)) :
    (d : ℤ) + V.data.e W ≤ (q : ℤ) + s := by
  let U := V.pullback (B.M.regular_fst (affine n).M)
  obtain ⟨hk, hI⟩ := joint_immersive hg hu hj hd
  obtain ⟨K, hK, hK', hkg, hf, _, hn⟩ := SolutionGraph.exists_flag_lift (B := base B n) U hk hI
  have hproj : project ∘ K = g := funext fun t => congrArg ProjectiveModel.Product.fst (congrFun hkg t)
  have hx (t) : project (K t) = g t := congrFun hproj t
  have hparam : param ∘ K = u := by
    funext t
    have ht := congrArg ProjectiveModel.Product.snd (congrFun hkg t)
    change (K t).fst.snd = PeriodAffine.into (u t) at ht
    change AffinePrincipal.vec _ (K t).fst.snd = u t
    rw [ht]
    exact PeriodAffine.coords_into _
  apply flag_cost (m := m) hK hK' hf _ (hproj.symm ▸ hw) hE _ _ (hparam.symm ▸ hfix) (hparam.symm ▸ hdep)
  · rw [hx 0]
    exact hn
  · rwa [hx 0]
  simpa only [hx] using hp

theorem center_cost (hg : B.M.Plot g) (hu : AnalyticAt ℂ u 0) (hE : ContinuousAt E 0)
    (hw : Locus (B := B) g W)
    (he : E 0 = (V.gradingProjector (g 0)).val)
    (hp : ∀ᶠ t in 𝓝 0, Preserves (E t) V.label (V.H (g 0) (g t)))
    (hfix : Controlled u E) (hdep : DimAtMost (𝓝 0) u q) (hj : B.M.rep (g 0) j ≠ 0)
    (hd : Function.Injective (fderiv ℂ (fun t => (B.M.chart j (g t), u t)) 0)) :
    (d : ℤ) + V.data.e W ≤ (q : ℤ) + V.pointOrbitRank (g 0) := by
  let x := g 0
  let P := V.gradingProjector x
  obtain ⟨b, hb, hi⟩ := P.clears
  let G := V.markedGroup_rational (V.covers x)
  let T : GradingProjector.LieWitness V.weight V.label (V.Q x) (V.H x x) b.natAbs (V.pointOrbitRank x) :=
    ⟨_, P, GradingLie.rational_lie G, GradingLie.closed_lie G,
      grade_mem_lie _ _ _ (V.polarized x x (V.covers x)).basis, le_rfl, b, hb, le_rfl, hi⟩
  exact center_cost_of_witness hg hu hE hw ⟨T, he⟩ hp hfix hdep hj hd

end
end ZilberPink.Coordinates.HorizontalDimension.MultiGraph
