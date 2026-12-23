import ZilberPink.Recenter.Connection
import ZilberPink.UpperChartsConnection

/-!
# Local arithmetic patches from projective frames
-/

/-!
## Arithmetic patches from a projective connection

Normalize the determinant by a local analytic scalar. In the new
frame the filtration is standard and the connection coefficients
are the entries of the trace-free form. Their regularity in the
unshifted affine coordinates gives regularity in every base chart.
The center need not be algebraic.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Matrix Filter
open scoped Topology
noncomputable section

variable {r d m : ℕ} {p : PrimeChart.Pol d} {A : Vec d → Mat r}

private theorem affine_regular (hp : p ≠ 0) {x : (obj p hp).X}
    (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m) (k : Fin d) :
    RegularOverAlgebraics ((model p).chart L.j ∘ L.g) (fun t => (back p (L.g t)).val k) := by
  refine ⟨MvPolynomial.X k.succ, MvPolynomial.X 0, ?_⟩
  filter_upwards [L.chart] with t ht
  simp only [MvPolynomial.eval₂_X]
  let v := (model p).rep (L.g t)
  change v 0 / v L.j ≠ 0 ∧ v k.succ / v 0 = (v k.succ / v L.j) / (v 0 / v L.j)
  have hn : v 0 ≠ 0 := nonzero p (L.g t)
  change v L.j ≠ 0 at ht
  exact ⟨div_ne_zero hn ht, by field_simp⟩

private theorem patch_of_system (hp : p ≠ 0) (V : Variation (obj p hp).M r) (x : (obj p hp).X)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hn : (A 0).det ≠ 0)
    (hf : ∀ᶠ t in 𝓝 0, ∀ q, step V.label (A t) q = step V.label (V.H x (shift x t)) q)
    (Γ : Vec d → Fin d → Mat r)
    (hΓ : ∀ k i j, RegularOverAlgebraics (fun t => (back p x).val + t) (fun t => Γ t k i j))
    (he : ∀ᶠ t in 𝓝 0, ∀ v, derivativeAt A t v = A t * (∑ k, v k • Γ t k))
    (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m) :
    ∃ D : V.ArithmeticPatch L, D.i = x ∧ ∀ t, D.c t = (A ((back p (L.g t)).val - (back p x).val))⁻¹ := by
  let w : Vec m → Vec (d+1) := (model p).chart L.j ∘ L.g
  let g : Vec m → Vec d := fun t => (back p (L.g t)).val
  let b := (back p x).val
  let u := fun t => g t - b
  have hu₀ : u 0 = 0 := by simp only [u, g, L.center, b, sub_self]
  have hu' (t) : shift x (u t) = L.g t := by
    have h : MvPolynomial.eval (back p (L.g t)).val p ≠ 0 := (back p (L.g t)).property
    simp only [shift, u, g, b, add_sub_cancel, dif_pos h]
    exact into_back p (L.g t)
  have hw : AnalyticAt ℂ w 0 := L.plot.analytic_chart L.chart.self_of_nhds
  have hg (k) : RegularOverAlgebraics w (fun t => g t k) := affine_regular hp L k
  have hga : AnalyticAt ℂ g 0 := analyticAt_pi_iff.mpr fun k => (hg k).analyticAt hw
  have hua : AnalyticAt ℂ u 0 := hga.sub analyticAt_const
  have hu : Tendsto u (𝓝 0) (𝓝 0) := hu₀ ▸ hua.continuousAt.tendsto
  let S := A ∘ u
  let c := fun t => (S t)⁻¹
  have hS (i j) : AnalyticAt ℂ (fun t => S t i j) 0 := (ha i j).comp_of_eq hua hu₀
  have hS₀ : (S 0).det ≠ 0 := by simpa only [S, Function.comp_apply, hu₀] using hn
  have hc := analytic_inverse_frame hS hS₀
  have hc₀ : (c 0).det ≠ 0 := ((S 0).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hS₀)).ne_zero
  have hb := (analytic_det_frame hS).continuousAt.eventually_ne hS₀
  have hSf : HorizontalFrame V.label (V.H x ∘ L.g) S := by
    refine V.horizontalFrame_of_flags L.plot (L.center.symm ▸ V.covers x) hS ?_
    filter_upwards [hb, hu.eventually hf] with t ht hk
    rw [hu'] at hk
    exact ⟨ht, hk⟩
  have hcs : ∀ᶠ t in 𝓝 0, c t * S t = 1 :=
    hb.mono fun _ ht => nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht)
  choose β hβ hd using fun k => (hg k).coframe hw
  let B := fun t l => ∑ k, β k t l • Γ (u t) k
  have hG (k i j) : RegularOverAlgebraics w (fun t => Γ (u t) k i j) := by
    apply (hΓ k i j).pullback hw.continuousAt hu
    simpa only [u, b, add_sub_cancel] using hg
  have hB (l i j) : RegularOverAlgebraics w (fun t => B t l i j) := by
    simp only [B, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact RegularOverAlgebraics.sum _ fun k => (hβ k l).mul (hG k i j)
  have hflag (i j : Fin r) : RegularOverAlgebraics w (fun t => (c t * S t) i j) := by
    have h : RegularOverAlgebraics w (fun _ => (1 : Mat r) i j) := by
      by_cases e : i = j <;> simp only [Matrix.one_apply, e, ↓reduceIte]
      · simpa using RegularOverAlgebraics.integerConstant (g := w) 1
      · simpa using RegularOverAlgebraics.integerConstant (g := w) 0
    exact h.congr (hcs.mono fun _ ht => congrArg (fun T : Mat r => T i j) ht.symm)
  have hdiff {l : ℕ} (T : Vec l → Mat r) (h : ∀ i j, AnalyticAt ℂ (fun t => T t i j) 0) :
      ∀ᶠ t in 𝓝 0, ∀ i j, DifferentiableAt ℂ (fun s => T s i j) t :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (h i j).eventually_analyticAt.mono fun _ h => h.differentiableAt
  have hhor : ∀ᶠ t in 𝓝 0, ∀ v, derivativeAt c t v = -((∑ l, fderiv ℂ w t v l • B t l) * c t) := by
    filter_upwards [hcs.eventually_nhds, hdiff S hS, hdiff c hc, hu.eventually (hdiff A ha),
      hu.eventually he, hga.eventually_analyticAt, eventually_all.mpr hd] with t hct ht ht' ha' he' hg' hd' v
    apply UpperCharts.derivative_inverse_solution ht ht' hct
    have hk (k) : fderiv ℂ u t v k = ∑ l, fderiv ℂ w t v l * β k t l := by
      rw [show fderiv ℂ u t = fderiv ℂ g t from fderiv_sub_const b]
      exact (DFunLike.congr_fun (fderiv_apply hg'.differentiableAt k) v).symm.trans (hd' k v)
    change derivativeAt (A ∘ u) t v = _
    rw [derivativeAt_comp ha' (hg'.differentiableAt.sub_const b), he']
    simp only [hk, B, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    rfl
  exact ⟨⟨x, V.covers x, S, hSf, c, hc, hc₀, ⟨B, hflag, hB, hhor⟩⟩, rfl, fun _ => rfl⟩

/-- Over a principal open, a projective frame with arithmetic
connection form gives an arithmetic patch centered at the same point
on any immersed plot. -/
theorem patch_of_form_with_matrix (hp : p ≠ 0) (V : Variation (obj p hp).M r) (x : (obj p hp).X) (hr : 0 < r)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hn : (A 0).det ≠ 0)
    (hf : ∀ᶠ t in 𝓝 0, ∀ q, step V.label (A t) q = step V.label (V.H x (shift x t)) q)
    (hΓ : ∀ k i j, RegularOverAlgebraics (fun t => (back p x).val + t)
      (fun t => form A t (Pi.single k 1) i j))
    (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m) :
    ∃ D : V.ArithmeticPatch L, D.i = x ∧ ∃ u : Vec m → ℂ, (∀ t, u t ≠ 0) ∧
      ∀ t, D.c t = (u t • A ((back p (L.g t)).val - (back p x).val))⁻¹ := by
  have nr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  let u := fun t => Complex.exp (Complex.log ((A 0).det / (A t).det) / r)
  have hlog : AnalyticAt ℂ (fun t => Complex.log ((A 0).det / (A t).det)) 0 :=
    (analyticAt_const.div (analytic_det_frame ha) hn).clog (by simp [hn])
  have hu : AnalyticAt ℂ u 0 := (hlog.div_const).cexp
  have hun t : u t ≠ 0 := Complex.exp_ne_zero _
  let S := fun t => u t • A t
  have hS (i j) : AnalyticAt ℂ (fun t => S t i j) 0 := hu.mul (ha i j)
  have hd := (analytic_det_frame ha).continuousAt.eventually_ne hn
  have he : (fun t => (S t).det) =ᶠ[𝓝 0] fun _ => (A 0).det := by
    filter_upwards [hd] with t ht
    simp only [S, det_smul, Fintype.card_fin, u, ← Complex.exp_nat_mul,
      mul_div_cancel₀ _ nr, Complex.exp_log (div_ne_zero hn ht), div_mul_cancel₀ _ ht]
  have hnS : (S 0).det ≠ 0 := fun h => hn (he.self_of_nhds.symm.trans h)
  have hSf : ∀ᶠ t in 𝓝 0, ∀ q, step V.label (S t) q = step V.label (V.H x (shift x t)) q :=
    hf.mono fun t ht q => (Fuchsian.BoundaryFamily.step_scalar (hun t) q).trans (ht q)
  suffices hdS : ∀ᶠ t in 𝓝 0, ∀ v, derivativeAt S t v = S t * (∑ k, v k • form A t (Pi.single k 1)) by
    obtain ⟨D, hD, hc⟩ := patch_of_system hp V x hS hnS hSf _ hΓ hdS L
    exact ⟨D, hD, fun t => u ((back p (L.g t)).val - (back p x).val), fun _ => hun _, hc⟩
  have hAt := eventually_all.mpr fun i => eventually_all.mpr fun j => (ha i j).eventually_analyticAt
  filter_upwards [hd, hAt, hu.eventually_analyticAt, he.eventually_nhds] with t ht htA htu hdet v
  have ha' (i j) : AnalyticAt ℂ (fun y => A (t + y) i j) 0 :=
    (htA i j).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero t)
  have hu' : AnalyticAt ℂ (fun y => u (t + y)) 0 :=
    htu.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero t)
  have hconst : (fun z => (S z).det) =ᶠ[𝓝 t] fun _ => (A 0).det := hdet
  have hS' : (S t).det ≠ 0 := fun h => hn (hconst.self_of_nhds.symm.trans h)
  have hstep (w) : derivativeAt S t w = S t * form A t w := by
    have hs := form_scale ha' (by simpa using ht) hr hu' (hun (t+0)) w
    change form (fun y => S (t+y)) 0 w = form (fun y => A (t+y)) 0 w at hs
    rw [form_shift, form_shift] at hs
    rw [← hs, form, hconst.fderiv_eq]
    simp [mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hS')]
  have hv : v = ∑ k, v k • Pi.single k (1 : ℂ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul]
  simp only [hstep, Finset.mul_sum, mul_smul_comm]

theorem patch_of_form (hp : p ≠ 0) (V : Variation (obj p hp).M r) (x : (obj p hp).X) (hr : 0 < r)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hn : (A 0).det ≠ 0)
    (hf : ∀ᶠ t in 𝓝 0, ∀ q, step V.label (A t) q = step V.label (V.H x (shift x t)) q)
    (hΓ : ∀ k i j, RegularOverAlgebraics (fun t => (back p x).val + t)
      (fun t => form A t (Pi.single k 1) i j))
    (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m) :
    ∃ D : V.ArithmeticPatch L, D.i = x := by
  obtain ⟨D, hD, _⟩ := patch_of_form_with_matrix hp V x hr ha hn hf hΓ L
  exact ⟨D, hD⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Arithmetic patches for a moving line in a plane

Use a normalized basis of the central flag. In order of increasing
Hodge label, the second column of the new frame spans the moving line.
Reordering the basis conjugates the connection form by a permutation.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Matrix Filter
open scoped Topology
noncomputable section

variable {r d m : ℕ} {p : PrimeChart.Pol d} {A : Vec d → Mat r}

theorem form_mul_right (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0)
    {T : Mat r} (hT : T.det ≠ 0) (v : Vec d) :
    form (fun y => A y * T) 0 v = T⁻¹ * form A 0 v * T := by
  have hz : derivativeAt (fun _ : Vec d => T) 0 v = 0 := by ext; simp [derivativeAt]
  unfold form
  rw [derivativeAt_mul (Ψ := fun _ => T) (fun i j => (ha i j).differentiableAt)
    (fun _ _ => differentiableAt_const _), hz, mul_zero, zero_add]
  simp only [det_mul, Matrix.mul_inv_rev, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT), mul_assoc]
  simp only [mul_comm _ T.det]
  rw [fderiv_const_mul (analytic_det_frame ha).differentiableAt]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_left_comm (r : ℂ) T.det, mul_div_mul_left _ _ hT]

theorem form_conjugate (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0)
    {C D : Mat r} (hC : C.det ≠ 0) (hD : D.det ≠ 0) :
    ∀ᶠ t in 𝓝 0, ∀ v, form (fun y => C * (A y * D)) t v = D⁻¹ * form A t v * D := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => (ha i j).eventually_analyticAt]
    with t ht v
  have hA (i j) : AnalyticAt ℂ (fun y => A (t+y) i j) 0 :=
    (ht i j).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero t)
  have hB (i j) : AnalyticAt ℂ (fun y => (A (t+y) * D) i j) 0 :=
    analytic_mul_frame (B := fun _ => D) hA (fun _ _ => analyticAt_const) i j
  rw [← form_shift (fun y => C * (A y * D))]
  change form (fun y => C * (A (t+y) * D)) 0 v = _
  rw [form_mul_left hB hC, form_mul_right hA hD, form_shift]

private def permute (lo : Fin 2) : Mat 2 := if lo = 0 then 1 else !![0, 1; 1, 0]

private theorem permute_sq (lo : Fin 2) : permute lo * permute lo = 1 := by
  unfold permute
  split
  · exact one_mul _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem permute_det (lo : Fin 2) : (permute lo).det ≠ 0 := by
  intro h
  have he := congrArg Matrix.det (permute_sq lo)
  simp [det_mul, h] at he

private theorem permute_apply (lo : Fin 2) (B : Mat 2) (i j : Fin 2) :
    (permute lo * B * permute lo) i j = B (if i = lo then 0 else 1) (if j = lo then 0 else 1) := by
  fin_cases lo <;> fin_cases i <;> fin_cases j <;> simp [permute, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

variable {lo hi : Fin 2}

private theorem plane_steps {a : Fin 2 → ℤ} (hl : a lo < a hi) {B C : Mat 2}
    (hB : B.det ≠ 0) (hC : C.det ≠ 0) (he : ∀ i, B i hi = C i hi) :
    ∀ q, step a B q = step a C q := by
  have hij : lo ≠ hi := fun he => hl.ne (congrArg a he)
  have hall (i : Fin 2) : i = lo ∨ i = hi := by omega
  refine steps_of_columns hC hB fun j => ?_
  rcases hall j with h | h
  · rw [h, mem_step_iff a C (isUnit_iff_ne_zero.mpr hC)]
    intro i hi'
    rcases hall i with h | h <;> rw [h] at hi' <;> omega
  rw [h]
  simp only [he]
  exact column_mem_step a C hi

/-- If the last column represents the moving line in increasing
label order, its arithmetic projective connection suffices. -/
theorem patch_of_plane (hp : p ≠ 0) (V : Variation (obj p hp).M 2) (x : (obj p hp).X)
    {C : Mat 2} {F R : Vec d → Mat 2} (h : Normalized V x C F) (hl : V.label lo < V.label hi)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => R t i j) 0) (hn : (R 0).det ≠ 0)
    (hR : ∀ᶠ t in 𝓝 0, R t 0 1 = F t lo hi ∧ R t 1 1 = 1)
    (hΓ : ∀ k i j, RegularOverAlgebraics (fun t => (back p x).val + t)
      (fun t => form R t (Pi.single k 1) i j))
    (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m) :
    ∃ D : V.ArithmeticPatch L, D.i = x := by
  have hij : hi ≠ lo := fun he => hl.ne' (congrArg V.label he)
  let P := permute lo
  have hP : P.det ≠ 0 := permute_det lo
  have hCP : (C * P).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero h.basis hP
  let A := fun t => (C * P) * (R t * P)
  have hA (i j) : AnalyticAt ℂ (fun t => A t i j) 0 :=
    analytic_mul_frame (A := fun _ => C * P) (B := fun t => R t * P) (fun _ _ => analyticAt_const)
      (analytic_mul_frame (B := fun _ => P) ha (fun _ _ => analyticAt_const)) i j
  have hd : (A 0).det ≠ 0 := by
    simp only [A, det_mul]
    exact mul_ne_zero (mul_ne_zero h.basis hP) (mul_ne_zero hn hP)
  refine patch_of_form hp V x (by decide) hA hd ?_ ?_ L
  · filter_upwards [h.flags, hR, (analytic_det_frame ha).continuousAt.eventually_ne hn] with t hf hr ht q
    have he (i) : (P * R t * P) i hi = F t i hi := by
      rw [permute_apply, if_neg hij]
      by_cases hi' : i = lo
      · simpa [hi'] using hr.1
      have hh : i = hi := by omega
      rw [if_neg hi', hh, hf.2.1 hi hi le_rfl, one_apply_eq, hr.2]
    have hn' : (P * R t * P).det ≠ 0 := by rw [det_mul, det_mul]; exact mul_ne_zero (mul_ne_zero hP ht) hP
    have hh (M : Mat 2) : step V.label (C * M) q = C.mulVec '' step V.label M q := columnSpace_mul ..
    rw [show A t = C * (P * R t * P) by simp only [A, mul_assoc], hh, plane_steps hl hn' hf.1 he, ← hh, hf.2.2]
  intro k i j
  apply (hΓ k (if i = lo then 0 else 1) (if j = lo then 0 else 1)).congr
  filter_upwards [form_conjugate ha hCP hP] with t ht
  have hs (v) : form A t v = P * form R t v * P := by
    change form (fun y => (C * P) * (R y * P)) t v = _
    rw [ht, show P⁻¹ = P from inv_eq_right_inv (permute_sq lo)]
  rw [hs, permute_apply]

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## The projective connection on the symmetric square

Work in increasing order of Hodge labels. A plane frame whose
last column is (z, 1) induces a three-dimensional frame with last
column (z², z, 1) and a middle column in the tangent plane of that
conic. Its trace-free connection is the derived symmetric square
of the original connection.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Matrix Filter
open scoped Topology
noncomputable section
variable {d m : ℕ} {R : Vec d → Mat 2}

/-- The symmetric square in coordinates `(a², a*b, b²)`. -/
def square (A : Mat 2) : Mat 3 :=
  !![A 0 0 * A 0 0, 2 * (A 0 0 * A 0 1), A 0 1 * A 0 1;
     A 0 0 * A 1 0, A 0 0 * A 1 1 + A 0 1 * A 1 0, A 0 1 * A 1 1;
     A 1 0 * A 1 0, 2 * (A 1 0 * A 1 1), A 1 1 * A 1 1]

private def derived (E : Mat 2) : Mat 3 :=
  !![2 * E 0 0, 2 * E 0 1, 0; E 1 0, E 0 0 + E 1 1, E 0 1; 0, 2 * E 1 0, 2 * E 1 1]

theorem det_square (A : Mat 2) : (square A).det = A.det ^ 3 := by
  simp [square, det_fin_two, det_fin_three]
  ring

private theorem analytic_square (h : ∀ i j, AnalyticAt ℂ (fun t => R t i j) 0) (i j : Fin 3) :
    AnalyticAt ℂ (fun t => square (R t) i j) 0 := by
  fin_cases i <;> fin_cases j <;>
    first | exact (h _ _).mul (h _ _) | exact analyticAt_const.mul ((h _ _).mul (h _ _))
          | exact ((h _ _).mul (h _ _)).add ((h _ _).mul (h _ _))

private theorem derived_shift (E : Mat 2) (a : ℂ) :
    derived (E - a • 1) = derived E - (2*a) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [derived] <;> ring

private theorem form_permute (A : Vec d → Mat 3) (e : Fin 3 ≃ Fin 3) (t v : Vec d) :
    form (fun y => (A y).submatrix e e) t v = (form A t v).submatrix e e := by
  have hd : derivativeAt (fun y => (A y).submatrix e e) t v = (derivativeAt A t v).submatrix e e := rfl
  simp only [form, hd, inv_submatrix_equiv, submatrix_mul_equiv, det_submatrix_equiv_self]
  ext i j
  simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply, e.injective.eq_iff]

private theorem square_derivative (ha : ∀ i j, AnalyticAt ℂ (fun t => R t i j) 0)
    (v : Vec d) (E : Mat 2) (he : derivativeAt R 0 v = R 0 * E) :
    derivativeAt (fun t => square (R t)) 0 v = square (R 0) * derived E := by
  have hd (i j : Fin 2) : fderiv ℂ (fun t => R t i j) 0 v = (R 0 * E) i j :=
    congrArg (fun A : Mat 2 => A i j) he
  have hh (i j a b : Fin 2) :
      fderiv ℂ (fun t => R t i j * R t a b) 0 v =
        R 0 i j * (R 0 * E) a b + R 0 a b * (R 0 * E) i j := by
    rw [fderiv_fun_mul (ha i j).differentiableAt (ha a b).differentiableAt]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hd]
  have h₂ (i j a b : Fin 2) :
      fderiv ℂ (fun t => 2 * (R t i j * R t a b)) 0 v =
        2 * fderiv ℂ (fun t => R t i j * R t a b) 0 v := by
    rw [fderiv_const_mul ((ha i j).fun_mul (ha a b)).differentiableAt]
    rfl
  have hadd := fderiv_fun_add ((ha 0 0).fun_mul (ha 1 1)).differentiableAt
    ((ha 0 1).fun_mul (ha 1 0)).differentiableAt
  ext i j
  change fderiv ℂ (fun t => square (R t) i j) 0 v = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [square, derived, h₂, hadd, hh, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem form_square (ha : ∀ i j, AnalyticAt ℂ (fun t => R t i j) 0)
    (hn : (R 0).det ≠ 0) (v : Vec d) :
    form (fun t => square (R t)) 0 v = derived (form R 0 v) := by
  let E := (R 0)⁻¹ * derivativeAt R 0 v
  have he : derivativeAt R 0 v = R 0 * E :=
    (mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn)).symm
  have hs : (square (R 0)).det ≠ 0 := by rw [det_square]; exact pow_ne_zero _ hn
  simp only [form, derived_shift, square_derivative ha v E he,
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hs), det_square]
  congr 2
  rw [show (fun y => (R y).det ^ 3) = (fun y => (R y).det) ^ 3 from rfl,
    fderiv_pow _ (analytic_det_frame ha).differentiableAt]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

variable {lo mid hi : Fin 3} {a : Fin 3 → ℤ}

private theorem ordered (h₁ : a lo < a mid) (h₂ : a mid < a hi) :
    ∃ e : Fin 3 ≃ Fin 3, e lo = 0 ∧ e mid = 1 ∧ e hi = 2 := by
  have hm : lo ≠ mid := fun he => h₁.ne (congrArg a he)
  have hh : mid ≠ hi := fun he => h₂.ne (congrArg a he)
  have hl : lo ≠ hi := fun he => (h₁.trans h₂).ne (congrArg a he)
  let f := ![lo, mid, hi]
  have hs : Function.Surjective f := by
    intro i
    have h : i = lo ∨ i = mid ∨ i = hi := by omega
    rcases h with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hs)
  exact ⟨e.symm, e.symm_apply_apply 0, e.symm_apply_apply 1, e.symm_apply_apply 2⟩

private theorem square_steps {F : Mat 3} {A : Mat 2}
    (h₁ : a lo < a mid) (h₂ : a mid < a hi) (e : Fin 3 ≃ Fin 3)
    (hlo : e lo = 0) (hm : e mid = 1) (hhi : e hi = 2)
    (hF : F.det ≠ 0) (hL : ∀ i j, a j ≤ a i → F i j = (1 : Mat 3) i j)
    (hlin : F lo mid = 2 * F mid hi) (hquad : F lo hi = (F mid hi)^2)
    (hA : A.det ≠ 0) (hf : A 0 1 = F mid hi) (hu : A 1 1 = 1) :
    ∀ q, step a ((square A).submatrix e e) q = step a F q := by
  let B := (square A).submatrix e e
  have hn : B.det ≠ 0 := by simp only [B, det_submatrix_equiv_self, det_square]; exact pow_ne_zero _ hA
  have hm' : mid ≠ lo := fun he => h₁.ne' (congrArg a he)
  have hh' : hi ≠ mid := fun he => h₂.ne' (congrArg a he)
  have hl' : hi ≠ lo := fun he => (h₁.trans h₂).ne' (congrArg a he)
  have hall (i : Fin 3) : i = lo ∨ i = mid ∨ i = hi := by omega
  have hm₀ := hL mid mid le_rfl
  have hh₀ := hL hi mid h₂.le
  have hh₁ := hL hi hi le_rfl
  have top : (fun i => B i hi) = (fun i => F i hi) := by
    funext i
    rcases hall i with h | h | h <;> rw [h] <;>
      simp [B, square, hlo, hm, hhi, hf, hu, hquad, hh₁, pow_two]
  have middle : (fun i => B i mid) =
      A.det • (fun i => F i mid) + (2 * A 1 0) • (fun i => F i hi) := by
    funext i
    rcases hall i with h | h | h <;> rw [h] <;>
      simp [B, square, hlo, hm, hhi, det_fin_two, hf, hu, hlin, hquad, hm₀, hh₀, hh₁, hh'] <;> ring
  have hup := column_mem_step a F hi
  have hU := isUnit_iff_ne_zero.mpr hF
  refine steps_of_columns hF hn fun j => ?_
  rcases hall j with h | h | h <;> rw [h]
  · rw [mem_step_iff a F hU]
    intro i hi'
    rcases hall i with h | h | h <;> rw [h] at hi' <;> omega
  · rw [middle]
    let S := stepSpace a F (a mid)
    apply S.add_mem (S.smul_mem _ (column_mem_step a F mid))
    apply S.smul_mem
    exact (mem_step_iff a F hU _ _).mpr fun i h =>
      (mem_step_iff a F hU _ _).mp hup i (fun h' => h (h₂.le.trans h'))
  · rw [top]; exact hup

private theorem regular_derived {w : Vec d → Vec d} {E : Vec d → Mat 2}
    (h : ∀ i j, RegularOverAlgebraics w (fun t => E t i j)) (i j : Fin 3) :
    RegularOverAlgebraics w (fun t => derived (E t) i j) := by
  have h₀ : RegularOverAlgebraics w (fun _ => 0) := by
    simpa using RegularOverAlgebraics.integerConstant (g := w) 0
  have h₂ : RegularOverAlgebraics w (fun _ => 2) := by
    simpa using RegularOverAlgebraics.integerConstant (g := w) 2
  fin_cases i <;> fin_cases j <;>
    first | exact h₀ | exact h _ _ | exact h₂.mul (h _ _) | exact (h 0 0).add (h 1 1)

variable {p : PrimeChart.Pol d} (hp : p ≠ 0)
    (V : Variation (obj p hp).M 3) (x : (obj p hp).X)
    {C : Mat 3} {F : Vec d → Mat 3} (hF : Normalized V x C F)
    (h₁ : V.label lo < V.label mid) (h₂ : V.label mid < V.label hi)
    (he : ∀ᶠ t in 𝓝 0, F t lo mid = 2 * F t mid hi ∧ F t lo hi = (F t mid hi)^2)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => R t i j) 0) (hn : (R 0).det ≠ 0)
    (hR : ∀ᶠ t in 𝓝 0, R t 0 1 = F t mid hi ∧ R t 1 1 = 1)
    (hΓ : ∀ k i j, RegularOverAlgebraics (fun t => (back p x).val + t)
      (fun t => form R t (Pi.single k 1) i j))
    (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m)
include hF h₁ h₂ he ha hn hR hΓ

/-- In increasing label order, the comparison is a scalar multiple
of the inverse of the symmetric-square frame in the flat marking. -/
theorem patch_of_symmetric_with_matrix :
    ∃ e : Fin 3 ≃ Fin 3, e lo = 0 ∧ e mid = 1 ∧ e hi = 2 ∧
    ∃ D : V.ArithmeticPatch L, D.i = x ∧ ∃ u : Vec m → ℂ, (∀ t, u t ≠ 0) ∧
      ∀ t, D.c t = (u t • (C * (square (R ((back p (L.g t)).val - (back p x).val))).submatrix e e))⁻¹ := by
  obtain ⟨e, hlow, hmid, hhigh⟩ := ordered h₁ h₂
  let S := fun t => (square (R t)).submatrix e e
  let A := fun t => C * S t
  have hs (i j) : AnalyticAt ℂ (fun t => S t i j) 0 := analytic_square ha (e i) (e j)
  have hA (i j) : AnalyticAt ℂ (fun t => A t i j) 0 :=
    analytic_mul_frame (A := fun _ => C) (fun _ _ => analyticAt_const) hs i j
  have hd : (A 0).det ≠ 0 := by
    simp only [A, S, det_mul, det_submatrix_equiv_self, det_square]
    exact mul_ne_zero hF.basis (pow_ne_zero _ hn)
  have ht := (analytic_det_frame ha).continuousAt.eventually_ne hn
  refine ⟨e, hlow, hmid, hhigh, ?_⟩
  refine patch_of_form_with_matrix hp V x (by decide) hA hd ?_ ?_ L
  · filter_upwards [ht, hF.flags, he, hR] with t ht' hf he' hr q
    have hstep : step V.label (S t) q = step V.label (F t) q :=
      square_steps h₁ h₂ e hlow hmid hhigh hf.1 hf.2.1 he'.1 he'.2 ht' hr.1 hr.2 q
    have hh (B : Mat 3) : step V.label (C * B) q = C.mulVec '' step V.label B q := columnSpace_mul ..
    rw [show A t = C * S t from rfl, hh, hstep, ← hh, hf.2.2]
  intro k i j
  apply (regular_derived (hΓ k) (e i) (e j)).congr
  filter_upwards [ht, eventually_all.mpr fun a => eventually_all.mpr fun b => (ha a b).eventually_analyticAt]
    with t ht' ha'
  have hU (a b) : AnalyticAt ℂ (fun y => R (t+y) a b) 0 :=
    (ha' a b).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero t)
  have hS (a b) : AnalyticAt ℂ (fun y => S (t+y) a b) 0 := analytic_square hU (e a) (e b)
  have heq (v) : form A t v = (derived (form R t v)).submatrix e e := by
    rw [← form_shift A, show (fun y => A (t+y)) = (fun y => C * S (t+y)) from rfl,
      form_mul_left hS hF.basis]
    change form (fun y => (square (R (t+y))).submatrix e e) 0 v = _
    rw [form_permute (fun y => square (R (t+y))), form_square hU (by simpa using ht'), form_shift]
  rw [heq, submatrix_apply]

/-- An arithmetic projective connection for the conic parameter
supplies an arithmetic patch in the original flat marking. -/
theorem patch_of_symmetric : ∃ D : V.ArithmeticPatch L, D.i = x := by
  obtain ⟨_, _, _, _, D, hD, _⟩ := patch_of_symmetric_with_matrix hp V x hF h₁ h₂ he ha hn hR hΓ L
  exact ⟨D, hD⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter
