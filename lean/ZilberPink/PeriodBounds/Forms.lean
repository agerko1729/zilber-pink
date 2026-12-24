import ZilberPink.AVAdjoint
import ZilberPink.BBTIndexTuple
import ZilberPink.FlagRank
import ZilberPink.PeriodBounds.Monodromy

/-! Zariski closed conditions on the span of regular matrix columns. -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Module Matrix EndHodge
noncomputable section

variable {n r : ℕ}

def columnSpan {X : Type} (v : X → Fin n → Mat r) (y : X) : Submodule ℂ (Mat r) :=
  Submodule.span ℂ (range (v y))

def RegularColumns (B : ModelObj) (v : B.X → Fin n → Mat r) : Prop :=
  ∀ j a b, B.M.RegularInCharts (AffineLine.model ∅) (fun y => AffineLine.of (v y j a b) (by simp))

variable {B : ModelObj} {v : B.X → Fin n → Mat r}

private theorem closed_eval {m : ℕ} (f : B.X → Vec m)
    (h : ∀ i, B.M.RegularInCharts (AffineLine.model ∅) (fun x => AffineLine.of (f x i) (by simp)))
    (P : MvPolynomial (Fin m) ℂ) : IsClosed {x | MvPolynomial.eval (f x) P = 0} := by
  have hp := PeriodAffine.isClosed_preimage (A := {w | MvPolynomial.eval w P = 0})
    (G := {P}) (by simp)
  simpa only [preimage_setOf_eq, Function.comp_apply, PeriodAffine.coords_into] using
    hp.preimage (PeriodAffine.regular_tuple h).continuous

private theorem closed_det {m : ℕ} (F : B.X → Mat m)
    (h : ∀ i j, B.M.RegularInCharts (AffineLine.model ∅) (fun x => AffineLine.of (F x i j) (by simp))) :
    IsClosed {x | (F x).det = 0} := by
  let T : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (m*m)) ℂ) :=
    fun i j => MvPolynomial.X (Segre.index i j)
  have he (x) : MvPolynomial.eval (pack (F x)) T.det = (F x).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    change MvPolynomial.eval _ (MvPolynomial.X _) = _
    simp
  simpa only [he] using closed_eval (B := B) (fun x => pack (F x)) (fun _ => h _ _) T.det

theorem RegularColumns.closed_rank_le (hv : RegularColumns B v) (k : ℕ) :
    IsClosed {y | finrank ℂ (columnSpan v y) ≤ k} := by
  let T (y : B.X) : Matrix (Fin (r*r)) (Fin n) ℂ := fun i j => pack (v y j) i
  have he (y) : (T y).rank = finrank ℂ (columnSpan v y) := by
    rw [rank_eq_finrank_span_cols]
    let e := (unpackEquiv r).symm
    change finrank ℂ (Submodule.span ℂ (range (e.toLinearMap ∘ v y))) = _
    rw [range_comp, ← Submodule.map_span, e.finrank_map_eq]
    rfl
  have h (y) : finrank ℂ (columnSpan v y) ≤ k ↔
      ∀ (s : Fin (k+1) → Fin (r*r)) (t : Fin (k+1) → Fin n), ((T y).submatrix s t).det = 0 := by
    rw [← he, ← not_lt, ← Nat.add_one_le_iff, FlagRank.rank_iff_minor]
    simp only [not_exists, not_not]
  simp_rw [h, setOf_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun t =>
    closed_det (B := B) (fun y => (T y).submatrix s t) fun i j => hv (t j) _ _

theorem RegularColumns.closed_le (hv : RegularColumns B v) (L : Submodule ℂ (Mat r)) :
    IsClosed {y | columnSpan v y ≤ L} := by
  obtain ⟨N, hN⟩ := L.exists_isCompl
  let e := unpackEquiv r
  let Q := LinearMap.toMatrix' (e.symm.toLinearMap.comp ((N.projection L hN.symm).comp e.toLinearMap))
  let P (i : Fin (r*r)) : MvPolynomial (Fin (r*r)) ℂ :=
    ∑ j, MvPolynomial.C (Q i j) * MvPolynomial.X j
  have he (X : Mat r) : X ∈ L ↔ ∀ i, MvPolynomial.eval (pack X) (P i) = 0 := by
    have hh : Q.mulVec (pack X) = e.symm (N.projection L hN.symm X) := by
      unfold Q
      rw [LinearMap.toMatrix'_mulVec]
      change e.symm (N.projection L hN.symm (e (e.symm X))) = _
      rw [e.apply_symm_apply]
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    change X ∈ L ↔ ∀ i, Q.mulVec (pack X) i = (0 : Vec (r*r)) i
    rw [← funext_iff, hh, map_eq_zero_iff _ e.symm.injective, Submodule.projection_apply_eq_zero_iff]
  simp only [columnSpan, Submodule.span_le, range_subset_iff, SetLike.mem_coe, he, setOf_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun i =>
    closed_eval (B := B) (fun y => pack (v y j)) (fun _ => hv j _ _) (P i)

end
end ZilberPink.Coordinates.HorizontalDimension

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

def Scalar (B : ModelObj) (f : B.X → ℂ) : Prop :=
  B.M.RegularInCharts (AffineLine.model ∅) (fun y => AffineLine.of (f y) (by simp))

end
end ZilberPink.Coordinates.HorizontalDimension

/-! Regular scalar coefficients and their local chart representations. -/

namespace ZilberPink.Coordinates.HorizontalDimension.Scalar

open Filter MvPolynomial
open scoped Topology
open private ratios from ZilberPink.BBTIndexTuple
noncomputable section

variable {B C : ModelObj} {f g : B.X → ℂ}

def Ratio (B : ModelObj) (f : B.X → ℂ) (x : B.X) (j : Fin B.n) : Prop :=
  ∃ p q : PrimeChart.Pol B.n, ∀ᶠ y in 𝓝 x,
    eval (B.M.chart j y) q ≠ 0 ∧ f y = eval (B.M.chart j y) p / eval (B.M.chart j y) q

theorem ratio (hf : Scalar B f) {x : B.X} {j : Fin B.n} (hx : B.M.rep x j ≠ 0) :
    Ratio B f x j := by
  obtain ⟨U, p, q, ho, hu, he⟩ := ratios hf hx
  exact ⟨p, q, Filter.mem_of_superset (ho.mem_nhds hu) he⟩

theorem of_ratio (h : ∀ x, ∃ j, B.M.rep x j ≠ 0 ∧ Ratio B f x j) : Scalar B f := by
  intro x
  obtain ⟨j, hj, p, q, he⟩ := h x
  have hu : ∀ᶠ y in 𝓝 x, B.M.rep y j ≠ 0 := (B.M.isOpen_chartDomain j).mem_nhds hj
  obtain ⟨U, hs, ho, hx⟩ := mem_nhds_iff.mp (hu.and he)
  refine ⟨U, j, 0, ![1,p], ![1,q], ho, hx, fun y hy => ⟨(hs hy).1, one_ne_zero, ?_⟩⟩
  rw [AffineLine.chart_zero, AffineLine.coord_of]
  intro k
  fin_cases k
  · simp
  exact (hs hy).2

theorem of_ratios (h : ∀ x j, B.M.rep x j ≠ 0 → Ratio B f x j) : Scalar B f := by
  refine of_ratio fun x => ?_
  obtain ⟨j, hj⟩ := Segre.exists_nonzero (B.M.nonzero x)
  exact ⟨j, hj, h x j hj⟩

theorem const (B : ModelObj) (c : ℂ) : Scalar B (fun _ => c) :=
  B.M.regular_const (AffineLine.model ∅) (AffineLine.of c (by simp))

theorem comp (hf : Scalar B f) {φ : C.X → B.X} (hφ : C.M.RegularInCharts B.M φ) :
    Scalar C (f ∘ φ) := by
  unfold Scalar at hf
  have h := hf.comp hφ
  exact h

theorem analytic (hf : Scalar B f) {d : ℕ} {φ : Vec d → B.X} (hφ : B.M.Plot φ) :
    AnalyticAt ℂ (f ∘ φ) 0 := by
  have ht := (ProjectiveModel.RegularInCharts.preservesPlots hf hφ).analytic_chart (j := 0) one_ne_zero
  simpa only [Function.comp_def, AffineLine.chart_zero, AffineLine.coord_of,
    Matrix.cons_val_one, Matrix.cons_val_zero] using analyticAt_pi_iff.mp ht 1

theorem add (hf : Scalar B f) (hg : Scalar B g) : Scalar B (fun x => f x + g x) := by
  refine of_ratios fun x j hj => ?_
  obtain ⟨p, q, h⟩ := hf.ratio hj
  obtain ⟨a, b, h'⟩ := hg.ratio hj
  refine ⟨p*b + a*q, q*b, ?_⟩
  filter_upwards [h, h'] with y hy hy'
  simp only [map_add, map_mul, hy.2, hy'.2]
  exact ⟨mul_ne_zero hy.1 hy'.1, by field_simp [hy.1, hy'.1]⟩

theorem mul (hf : Scalar B f) (hg : Scalar B g) : Scalar B (fun x => f x * g x) := by
  refine of_ratios fun x j hj => ?_
  obtain ⟨p, q, h⟩ := hf.ratio hj
  obtain ⟨a, b, h'⟩ := hg.ratio hj
  refine ⟨p*a, q*b, ?_⟩
  filter_upwards [h, h'] with y hy hy'
  simp only [map_mul, hy.2, hy'.2]
  exact ⟨mul_ne_zero hy.1 hy'.1, div_mul_div_comm ..⟩

theorem neg (hf : Scalar B f) : Scalar B (fun x => -f x) := by
  simpa using (const B (-1)).mul hf

theorem inv (hf : Scalar B f) (hn : ∀ x, f x ≠ 0) : Scalar B (fun x => (f x)⁻¹) := by
  refine of_ratios fun x j hj => ?_
  obtain ⟨p, q, h⟩ := hf.ratio hj
  refine ⟨q, p, ?_⟩
  filter_upwards [h] with y hy
  exact ⟨fun he => hn y (by rw [hy.2, he, zero_div]), by rw [hy.2, inv_div]⟩

def algebra (B : ModelObj) : Subalgebra ℂ (B.X → ℂ) where
  carrier := {f | Scalar B f}
  algebraMap_mem' := const B
  zero_mem' := const B 0
  one_mem' := const B 1
  add_mem' := add
  mul_mem' := mul

theorem sum {I : Type*} (s : Finset I) {h : I → B.X → ℂ}
    (hh : ∀ i ∈ s, Scalar B (h i)) : Scalar B (fun x => ∑ i ∈ s, h i x) := by
  rw [show (fun x => ∑ i ∈ s, h i x) = ∑ i ∈ s, h i from funext fun _ => (Finset.sum_apply ..).symm]
  exact (algebra B).sum_mem hh

end
end ZilberPink.Coordinates.HorizontalDimension.Scalar

/-! ## Regular matrix operations and their derivatives -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter Matrix EndHodge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r n d : ℕ}

def RegularMatrix (B : ModelObj) (M : B.X → Mat r) : Prop :=
  ∀ i j, Scalar B (fun x => M x i j)

variable {B : ModelObj} {M N : B.X → Mat r}

theorem RegularMatrix.const (B : ModelObj) (A : Mat r) : RegularMatrix B (fun _ => A) :=
  fun i j => Scalar.const B (A i j)

theorem RegularMatrix.mul (h : RegularMatrix B M) (k : RegularMatrix B N) :
    RegularMatrix B (fun x => M x * N x) :=
  fun i j => Scalar.sum Finset.univ fun l _ => (h i l).mul (k l j)

theorem RegularMatrix.inv (h : RegularMatrix B M) (hn : ∀ x, (M x).det ≠ 0) :
    RegularMatrix B (fun x => (M x)⁻¹) := by
  let T : Matrix (Fin r) (Fin r) (Scalar.algebra B) := fun i j => ⟨_, h i j⟩
  let e (x : B.X) : (Scalar.algebra B) →+* ℂ :=
    (Pi.evalRingHom (fun _ : B.X => ℂ) x).comp (Scalar.algebra B).val.toRingHom
  have he (x) : (e x).mapMatrix T = M x := rfl
  have hd : Scalar B (fun x => (M x).det) := by
    have hk (x) : (M x).det = e x T.det := by rw [(e x).map_det, he]
    simp_rw [hk]
    exact T.det.property
  intro i j
  have ha : Scalar B (fun x => (M x).adjugate i j) := by
    have hk (x) : (M x).adjugate = (e x).mapMatrix T.adjugate := by rw [(e x).map_adjugate, he]
    simp_rw [hk]
    exact (T.adjugate i j).property
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact (hd.inv hn).mul ha

theorem RegularMatrix.analytic (h : RegularMatrix B M) {g : Vec d → B.X} (hg : B.M.Plot g) :
    AnalyticAt ℂ (M ∘ g) 0 :=
  analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => (h i j).analytic hg

private def basisMatrix (i : Fin (r*r)) : Mat r := unpack ((Pi.basisFun ℂ _) i)

private theorem derivative_expansion {F : Vec d → Mat r} {t : Vec d}
    (h : DifferentiableAt ℂ F t) (v : Vec d) :
    ∑ i, fderiv ℂ (fun s => pack (F s) i) t v • basisMatrix i = fderiv ℂ F t v := by
  let e := unpackEquiv r
  have he (i) : fderiv ℂ (fun s => pack (F s) i) t v = pack (fderiv ℂ F t v) i := by
    let p := (LinearMap.proj i).comp e.symm.toLinearMap
    exact DFunLike.congr_fun (p.toContinuousLinearMap.hasFDerivAt.comp t h.hasFDerivAt).fderiv v
  simp_rw [he]
  have hs := congrArg e ((Pi.basisFun ℂ (Fin (r*r))).sum_repr (e.symm (fderiv ℂ F t v)))
  simp only [Pi.basisFun_repr, map_sum, map_smul, e.apply_symm_apply] at hs
  exact hs

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## The differential image of a regular matrix equation
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {d r : ℕ}

private theorem range_columns (f : Vec d →ₗ[ℂ] Mat r) (F : Mat r) (D : Fin d → Mat r)
    (he : ∀ k, f (Pi.single k 1) = F * D k) :
    f.range = (Submodule.span ℂ (range D)).map (LinearMap.mulLeft ℂ F) := by
  let b := Pi.basisFun ℂ (Fin d)
  have he' : f ∘ b = (LinearMap.mulLeft ℂ F) ∘ D := by
    funext k
    change f (b k) = F * D k
    rw [show b k = Pi.single k 1 from Pi.basisFun_apply _ _ k, he]
  rw [Submodule.map_span, ← range_comp, ← he', range_comp, ← Submodule.map_span,
    b.span_eq, Submodule.map_top]

end
end ZilberPink.Coordinates.HorizontalDimension
