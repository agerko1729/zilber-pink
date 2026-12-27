import ZilberPink.GlobalCounts.Projectors
import ZilberPink.GlobalCounts.Witness
import ZilberPink.ABSFlow
import ZilberPink.ACHBranch
import ZilberPink.CompactCounts.Markings

/-!
# Translating a marked projector by logarithmic offsets

Commuting nilpotent logarithms act through polynomial matrices. The
original projector and the offsets therefore control the translated
operator under field derivations. The joint dimension bound can use
the dimension of a linear space containing the offsets.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.JointGraph

open EndHodge Matrix Set ArithmeticDerivation
noncomputable section
variable {n : ℕ}

def PolynomialMatrix (G : ℂ → Mat n) : Prop :=
  ∀ i j, ∃ p : Polynomial ℂ, ∀ z, p.eval z = G z i j

private theorem PolynomialMatrix.constants {G : ℂ → Mat n} (h : PolynomialMatrix G) :
    ∃ A : Set ℂ, A.Finite ∧ ∀ (δ : ArithmeticDerivation), δ ∈ fixing A →
      ∀ z : ℂ, δ z = 0 → δ.mat (G z) = 0 := by
  choose p hp using h
  let A := ⋃ i, ⋃ j, (p i j).coeff '' ((p i j).support : Set ℕ)
  refine ⟨A, finite_iUnion fun i => finite_iUnion fun j => (p i j).support.finite_toSet.image _, ?_⟩
  intro δ hδ z hz
  ext i j
  change δ (G z i j) = 0
  rw [← hp, Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hc := hδ _ (mem_iUnion₂.mpr ⟨i, j, l, hl, rfl⟩ : (p i j).coeff l ∈ A)
  simp [δ.leibniz, δ.leibniz_pow, hz, hc]

open private Tensor.exp_poly from ZilberPink.ABSFlow

theorem PolynomialMatrix.phase {N : Mat n} (hN : IsNilpotent N) :
    PolynomialMatrix (HodgeMinors.phase N) := fun i j => Tensor.exp_poly hN i j

theorem PolynomialMatrix.neg_arg {F : ℂ → Mat n} (h : PolynomialMatrix F) :
    PolynomialMatrix (fun z => F (-z)) := by
  intro i j
  obtain ⟨p, hp⟩ := h i j
  exact ⟨p.comp (-Polynomial.X), fun z => by rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, hp]⟩

theorem PolynomialMatrix.action {F K : ℂ → Mat n} (h : PolynomialMatrix F) (hk : PolynomialMatrix K)
    (hinv : ∀ z, K z * F z = 1) : PolynomialMatrix (fun z => EndHodge.action (F z)) := by
  intro x y
  obtain ⟨i, j, rfl⟩ := EndHodge.exists_index x
  obtain ⟨l, m, rfl⟩ := EndHodge.exists_index y
  obtain ⟨p, hp⟩ := h i l
  obtain ⟨q, hq⟩ := hk m j
  exact ⟨p * q, fun z => by simp only [Polynomial.eval_mul, hp, hq, action_index, Matrix.inv_eq_left_inv (hinv z)]⟩

end
end ZilberPink.Coordinates.HorizontalDimension.JointGraph

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter Set ArithmeticDerivation Module
open scoped Topology
noncomputable section

variable {I : Type} {l : Filter I} {m n d p q : ℕ}

/-- A tuple may be known to lie in a smaller linear space. -/
theorem DimAtMost.of_submodule {u : I → Vec n} (V : Submodule ℂ (Vec n)) (h : ∀ᶠ i in l, u i ∈ V) :
    DimAtMost l u (finrank ℂ V) := by
  let e := (finBasis ℂ V).equivFun
  let z := e ∘ V.subtype.leftInverse ∘ u
  have hz : DimAtMost l z (finrank ℂ V) := by
    refine ⟨univ, univ_mem, 0, fun J hJ => ?_⟩
    exact (hJ.not_ge (by simpa using Finset.card_le_univ J)).elim
  let L := V.subtype.comp e.symm.toLinearMap
  obtain ⟨U, hU, b, hb⟩ := hz.linearMap L
  refine ⟨U ∩ {i | u i ∈ V}, inter_mem hU h, b, fun J hJ => ?_⟩
  obtain ⟨P, hP, hd, hv, he⟩ := hb J hJ
  refine ⟨P, hP, hd, hv, fun t => ?_⟩
  have heq : L (z t.val) = u t.val := by
    change (e.symm (e (V.subtype.leftInverse (u t.val)))).val = u t.val
    rw [e.symm_apply_apply]
    exact congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj V.ker_subtype ⟨_, t.property.2⟩)
  change MvPolynomial.eval (u t.val) P = 0
  rw [← heq]
  exact he ⟨t.val, t.property.1⟩

theorem DimAtMost.append {u : Vec d → Vec n} {v : Vec d → Vec m}
    (hu : DimAtMost (𝓝 0) u p) (hv : DimAtMost (𝓝 0) v q)
    (ha : AnalyticAt ℂ u 0) (hb : AnalyticAt ℂ v 0) :
    DimAtMost (𝓝 0) (fun t => Fin.append (u t) (v t)) (p + q) := by
  obtain ⟨A, hA, hu⟩ := hu.exists_constants
  obtain ⟨B, hB, hv⟩ := hv.exists_constants
  apply DimAtMost.of_directions (Segre.analyticAt_append ha hb) (hA.union hB)
  filter_upwards [hu, hv] with t hu hv
  refine (append_bound _ _ _).trans (add_le_add ?_ ?_)
  · exact (Submodule.finrank_mono (directions_anti subset_union_left _)).trans hu
  exact (Submodule.finrank_mono (directions_anti (subset_union_right.trans subset_union_left) _)).trans hv

namespace MultiGraph
open EndHodge Matrix
open scoped Matrix.Norms.Elementwise

variable {s : Vec d → Vec n} {P : Vec d → Mat m}

theorem Controlled.inv (h : Controlled s P) (hu : ∀ᶠ t in 𝓝 0, (P t).det ≠ 0) :
    Controlled s (fun t => (P t)⁻¹) := by
  obtain ⟨A, hA, ha⟩ := h
  refine ⟨A, hA, ?_⟩
  filter_upwards [ha, hu] with t ht hu δ hδ hs
  simp [δ.mat_inv hu, ht δ hδ hs]

theorem Controlled.action (h : Controlled s P) (hu : ∀ᶠ t in 𝓝 0, (P t).det ≠ 0) :
    Controlled s (fun t => EndHodge.action (P t)) := by
  obtain ⟨A, hA, ha⟩ := h
  refine ⟨A, hA, ?_⟩
  filter_upwards [ha, hu] with t ht hu δ hδ hs
  have hz := ht δ hδ hs
  have hi : δ.mat (P t)⁻¹ = 0 := by simp [δ.mat_inv hu, hz]
  ext x y
  obtain ⟨i, j, rfl⟩ := EndHodge.exists_index x
  obtain ⟨a, b, rfl⟩ := EndHodge.exists_index y
  change δ (EndHodge.action (P t) (Segre.index i j) (Segre.index a b)) = 0
  rw [action_index, δ.leibniz, show δ (P t i a) = 0 from congrFun (congrFun hz i) a,
    show δ ((P t)⁻¹ b j) = 0 from congrFun (congrFun hi b) j]
  simp

theorem Controlled.coord {G : ℂ → Mat m} (h : JointGraph.PolynomialMatrix G) (i : Fin n) :
    Controlled s (fun t => G (s t i)) := by
  obtain ⟨A, hA, ha⟩ := JointGraph.PolynomialMatrix.constants h
  exact ⟨A, hA, .of_forall fun t δ hδ hs => ha δ hδ _ (hs i)⟩

theorem Controlled.cusp_action {N : Fin n → Mat m} (h : JointCusp.Logs N) :
    Controlled s (JointCusp.action N ∘ s) := by
  have H (I : Finset (Fin n)) : Controlled s (fun t => NormedSpace.exp (∑ i ∈ I, s t i • N i)) := by
    induction I using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using Controlled.const (u := s) (NormedSpace.exp (0 : Mat m))
    | @insert i I hi ih =>
      simp_rw [JointCusp.action_insert h.commute hi]
      exact (Controlled.coord (JointGraph.PolynomialMatrix.phase (h.nilp i)) i).mul ih
  exact H Finset.univ

theorem Controlled.cusp_action_neg {N : Fin n → Mat m} (h : JointCusp.Logs N) :
    Controlled s (fun t => JointCusp.action N (-s t)) := by
  have H := (Controlled.cusp_action (s := s) h).inv
    (.of_forall fun t => JointCusp.action_det h.commute (s t))
  have he (t) : (JointCusp.action N (s t))⁻¹ = JointCusp.action N (-s t) := by
    simpa only [neg_neg] using JointCusp.action_inv h.commute (-s t)
  simpa only [Function.comp_apply, he] using H

/-- Joint tuple of the bounded matrix and free offsets. -/
def witness (P : Vec d → Mat m) (s : Vec d → Vec n) (t : Vec d) : Vec (m * m + n) :=
  Fin.append (pack (P t)) (s t)

theorem Controlled.witness_matrix (P : Vec d → Mat m) (s : Vec d → Vec n) :
    Controlled (witness P s) P := by
  refine ⟨∅, finite_empty, .of_forall fun t δ _ ht => ?_⟩
  ext i j
  simpa [witness, ArithmeticDerivation.mat] using ht (Fin.castAdd n (Segre.index i j))

theorem Controlled.witness_offsets {k : ℕ} {T : Vec d → Mat k} (h : Controlled s T) (P : Vec d → Mat m) :
    Controlled (witness P s) T := by
  obtain ⟨A, hA, ha⟩ := h
  refine ⟨A, hA, ha.mono fun t ht δ hδ hu => ht δ hδ (fun i => ?_)⟩
  simpa only [witness, Fin.append_right] using hu (Fin.natAdd (m * m) i)

theorem witness_data {k : ℕ} {v : Vec d → Vec k} (hv : AnalyticAt ℂ v 0) (hP : AnalyticAt ℂ P 0)
    (hs : AnalyticAt ℂ s 0) (hq : DimAtMost (𝓝 0) (pack ∘ P) q) (hp : DimAtMost (𝓝 0) s p)
    (hd : Function.Injective (fderiv ℂ (fun t => (v t, P t, s t)) 0)) :
    AnalyticAt ℂ (witness P s) 0 ∧ DimAtMost (𝓝 0) (witness P s) (q + p) ∧
      Function.Injective (fderiv ℂ (fun t => (v t, witness P s t)) 0) := by
  let e := (unpackEquiv m).toContinuousLinearEquiv
  have h : AnalyticAt ℂ (pack ∘ P) 0 := (e.symm.analyticAt _).comp hP
  have ha : AnalyticAt ℂ (witness P s) 0 := Segre.analyticAt_append h hs
  refine ⟨ha, hq.append hp h hs, ?_⟩
  let F := fun t => (v t, witness P s t)
  let C := fun y : Vec k × Vec (m * m + n) => (y.1, e (HodgeSum.left y.2), HodgeSum.right y.2)
  have hF : AnalyticAt ℂ F 0 := hv.prod ha
  have hC : AnalyticAt ℂ C (F 0) :=
    analyticAt_fst.prod (((e.analyticAt _).comp ((Segre.analyticAt_restrict _ _).comp analyticAt_snd)).prod
      ((Segre.analyticAt_restrict _ _).comp analyticAt_snd))
  have he : C ∘ F = fun t => (v t, P t, s t) := by
    funext t
    simp only [Function.comp_apply, C, F, witness, HodgeSum.left_append, HodgeSum.right_append]
    exact congrArg (fun z => (v t, z, s t)) (unpack_pack (P t))
  have hder := (hC.differentiableAt.hasFDerivAt.comp 0 hF.differentiableAt.hasFDerivAt).fderiv
  rw [he] at hder
  intro a b hab
  exact hd ((DFunLike.congr_fun hder a).trans
    ((congrArg (fderiv ℂ C (F 0)) hab).trans (DFunLike.congr_fun hder b).symm))

theorem Controlled.frame {G H : Vec d → Mat m} (hg : Controlled s G) (hh : Controlled s H) (P : Vec d → Mat m) :
    Controlled (witness P s) (fun t => G t * P t * H t) :=
  ((hg.witness_offsets P).mul (Controlled.witness_matrix P s)).mul (hh.witness_offsets P)

end MultiGraph
end
end ZilberPink.Coordinates.HorizontalDimension

namespace ZilberPink.Coordinates.Variation.PowerCusp
open JointCusp GradeProjection EndHodge GradingProjector HorizontalDimension Set Filter Matrix
open MultiGraph (Controlled)

open private JointGraph.action_transport from ZilberPink.CompactCounts.Markings
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r k d l n q p : ℕ} {V : Variation B.M r} {f : Vec k × Vec d → B.X}
    (P : V.PowerCusp f) {z : Vec l → Vec k × Vec d} {s : Vec l → Vec n}
    {j : Fin B.n} {W Y : Subvariety B.X} {M G H : Vec l → Mat (r * r)}

/-- Joint parameter cost in an integral chart with any number of logarithms. -/
theorem parameter_cost_of_witness {N : ℕ} {b : ℤ} (hz : AnalyticAt ℂ z 0) (ha : z 0 ∈ region k d)
    (hg : B.M.Plot (P.value ∘ z)) (hs : AnalyticAt ℂ s 0) (hM : ContinuousAt M 0)
    (hw : Locus (B := B) (P.value ∘ z) W)
    (S : LieWitness V.weight V.label (V.Q P.center) (P.H (z 0)) N b) (he : M 0 = S.P.val)
    (hp : ∀ᶠ t in 𝓝 0, Preserves (M t) V.label (P.H (z t)))
    (hc : Controlled s M) (hdep : DimAtMost (𝓝 0) s q)
    (hj : B.M.rep (P.value (z 0)) j ≠ 0)
    (hd : Function.Injective (fderiv ℂ (fun t => (B.M.chart j (P.value (z t)), s t)) 0)) :
    (l : ℤ) + V.data.e W ≤ (q : ℤ) + b := by
  obtain ⟨γ, hγ⟩ := P.coherent_transport hz ha hg
  let E := V.transportChange γ
  let J := E.endChange
  have hT : ContinuousAt (J.act ∘ M) 0 := ((sandwich J.l J.v).toContinuousLinearMap.continuous.continuousAt).comp hM
  have hfix : Controlled s (J.act ∘ M) := ((Controlled.const J.l).mul hc).mul (Controlled.const J.v)
  obtain ⟨T, hT'⟩ := S.marked E (V.transportChange_integral γ)
    (P.pencils.marked _ ha).1 (V.polarized _ _ (V.covers _)) (V.transportChange_isometry γ) hγ.self_of_nhds
  have hpr : ∀ᶠ t in 𝓝 0, Preserves (J.act (M t)) V.label (V.H (P.value (z 0)) (P.value (z t))) := by
    filter_upwards [hp, hγ] with t ht hv
    intro X hX
    have hr := E.reverse.maps_parabolic (fun l => E.reverse_image (hv l)) hX
    rw [← E.act_reverse X, JointGraph.action_transport]
    exact E.maps_parabolic hv (ht _ hr)
  exact MultiGraph.center_cost_of_witness (V := V) (g := fun t => P.value (z t)) (E := fun t => J.act (M t))
    hg hs hT hw ⟨T, (congrArg J.act he).trans hT'.symm⟩ hpr hfix hdep hj hd

/-- A witness below the defect of every larger competitor still forces
the recorded base point to be stationary. -/
theorem separating_offsets (hz : AnalyticAt ℂ z 0) (ha : z 0 ∈ region k d)
    (hg : B.M.Plot (P.value ∘ z)) (hM : AnalyticAt ℂ M 0) (hs : AnalyticAt ℂ s 0)
    (hG : ContinuousAt G 0) (hH : ContinuousAt H 0) (hcG : Controlled s G) (hcH : Controlled s H)
    (hy : ∀ᶠ t in 𝓝 0, P.value (z t) ∈ (Y : Set B.X))
    (S : P.SeparatingProjector Y ha) (he : G 0 * M 0 * H 0 = S.val)
    (hpr : ∀ᶠ t in 𝓝 0, Preserves (G t * M t * H t) V.label (P.H (z t)))
    (hq : DimAtMost (𝓝 0) (pack ∘ M) q) (hp : DimAtMost (𝓝 0) s p)
    (hj : B.M.rep (P.value (z 0)) j ≠ 0)
    (hd : Function.Injective (fderiv ℂ (fun t => (B.M.chart j (P.value (z t)), M t, s t)) 0))
    (hl : q + p ≤ l) : ∀ᶠ t in 𝓝 0, P.value (z t) = P.value (z 0) := by
  obtain ⟨hu, hb, hi⟩ := MultiGraph.witness_data (hg.analytic_chart hj) hM hs hq hp hd
  by_contra hm
  obtain ⟨Z, hZ⟩ := exists_locus hg
  have hlt : ZilberPink.point (P.value (z 0)) < Z := by
    refine lt_of_le_of_ne (singleton_subset_iff.mpr hZ.lands.self_of_nhds) ?_
    intro h
    exact hm (hZ.lands.mono fun _ hh => h.ge hh)
  have hh := S.separates Z (hZ.minimal _ Y.isClosed hy) hlt
  have h := P.parameter_cost_of_witness hz ha hg hu ((hG.mul hM.continuousAt).mul hH) hZ S.witness he hpr
    (hcG.frame hcH M) hb hj hi
  omega

/-- Joint parameter cost in an integral chart with any number of logarithms. -/
theorem parameter_cost (hz : AnalyticAt ℂ z 0) (ha : z 0 ∈ region k d)
    (hg : B.M.Plot (P.value ∘ z)) (hs : AnalyticAt ℂ s 0) (hM : ContinuousAt M 0)
    (hw : Locus (B := B) (P.value ∘ z) W)
    (S : P.FullProjector ha) (he : M 0 = S.val)
    (hp : ∀ᶠ t in 𝓝 0, Preserves (M t) V.label (P.H (z t)))
    (hc : Controlled s M) (hdep : DimAtMost (𝓝 0) s q)
    (hj : B.M.rep (P.value (z 0)) j ≠ 0)
    (hd : Function.Injective (fderiv ℂ (fun t => (B.M.chart j (P.value (z t)), s t)) 0)) :
    (l : ℤ) + V.data.e W ≤ (q : ℤ) + V.pointOrbitRank (P.value (z 0)) := by
  obtain ⟨γ, hγ⟩ := P.coherent_transport hz ha hg
  let E := V.transportChange γ
  let J := E.endChange
  have hT : ContinuousAt (J.act ∘ M) 0 := ((sandwich J.l J.v).toContinuousLinearMap.continuous.continuousAt).comp hM
  have hfix : Controlled s (J.act ∘ M) := ((Controlled.const J.l).mul hc).mul (Controlled.const J.v)
  have hcenter : J.act (M 0) = (V.gradingProjector (P.value (z 0))).val := by
    rw [he]
    exact center_projector P ha S γ hγ.self_of_nhds
  have hpr : ∀ᶠ t in 𝓝 0, Preserves (J.act (M t)) V.label (V.H (P.value (z 0)) (P.value (z t))) := by
    filter_upwards [hp, hγ] with t ht hv
    intro X hX
    have hr := E.reverse.maps_parabolic (fun l => E.reverse_image (hv l)) hX
    rw [← E.act_reverse X, JointGraph.action_transport]
    exact E.maps_parabolic hv (ht _ hr)
  exact MultiGraph.center_cost (V := V) (g := fun t => P.value (z t)) (E := fun t => J.act (M t))
    hg hs hT hw hcenter hpr hfix hdep hj hd

theorem optimal_parameter (hz : AnalyticAt ℂ z 0) (ha : z 0 ∈ region k d)
    (hg : B.M.Plot (P.value ∘ z)) (hs : AnalyticAt ℂ s 0) (hM : ContinuousAt M 0)
    (hy : ∀ᶠ t in 𝓝 0, P.value (z t) ∈ (Y : Set B.X))
    (ho : ZilberPink.point (P.value (z 0)) ∈ optima V.data.e (inside (Y : Set B.X)))
    (S : P.FullProjector ha) (he : M 0 = S.val)
    (hp : ∀ᶠ t in 𝓝 0, Preserves (M t) V.label (P.H (z t)))
    (hc : Controlled s M) (hdep : DimAtMost (𝓝 0) s q)
    (hj : B.M.rep (P.value (z 0)) j ≠ 0)
    (hd : Function.Injective (fderiv ℂ (fun t => (B.M.chart j (P.value (z t)), s t)) 0))
    (hl : q ≤ l) : ∀ᶠ t in 𝓝 0, P.value (z t) = P.value (z 0) := by
  by_contra hm
  obtain ⟨Z, hZ⟩ := exists_locus hg
  have hlt : ZilberPink.point (P.value (z 0)) < Z := by
    refine lt_of_le_of_ne (singleton_subset_iff.mpr hZ.lands.self_of_nhds) ?_
    intro h
    exact hm (hZ.lands.mono fun _ hh => h.ge hh)
  have h := ho.2 Z (hZ.minimal _ Y.isClosed hy) hlt
  rw [V.source_defect_point] at h
  have h' := P.parameter_cost hz ha hg hs hM hZ S he hp hc hdep hj hd
  omega

/-- Allow constrained offsets, charging their algebraic dimension only. -/
theorem optimal_offsets (hz : AnalyticAt ℂ z 0) (ha : z 0 ∈ region k d)
    (hg : B.M.Plot (P.value ∘ z)) (hM : AnalyticAt ℂ M 0) (hs : AnalyticAt ℂ s 0)
    (hG : ContinuousAt G 0) (hH : ContinuousAt H 0) (hcG : Controlled s G) (hcH : Controlled s H)
    (hy : ∀ᶠ t in 𝓝 0, P.value (z t) ∈ (Y : Set B.X))
    (ho : ZilberPink.point (P.value (z 0)) ∈ optima V.data.e (inside (Y : Set B.X)))
    (S : P.FullProjector ha) (he : G 0 * M 0 * H 0 = S.val)
    (hpr : ∀ᶠ t in 𝓝 0, Preserves (G t * M t * H t) V.label (P.H (z t)))
    (hq : DimAtMost (𝓝 0) (pack ∘ M) q) (hp : DimAtMost (𝓝 0) s p)
    (hj : B.M.rep (P.value (z 0)) j ≠ 0)
    (hd : Function.Injective (fderiv ℂ (fun t => (B.M.chart j (P.value (z t)), M t, s t)) 0))
    (hl : q + p ≤ l) : ∀ᶠ t in 𝓝 0, P.value (z t) = P.value (z 0) := by
  obtain ⟨hu, hb, hi⟩ := MultiGraph.witness_data (hg.analytic_chart hj) hM hs hq hp hd
  exact P.optimal_parameter hz ha hg hu ((hG.mul hM.continuousAt).mul hH) hy ho S he hpr
    (hcG.frame hcH M) hb hj hi hl

end
end ZilberPink.Coordinates.Variation.PowerCusp
