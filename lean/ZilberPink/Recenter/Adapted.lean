import ZilberPink.Recenter.Patch
import ZilberPink.Recenter.JetFrames

/-!
# Arithmetic filtered frames with a flat bilinear operation
-/

/-!
## An arithmetic basis of an analytic filtration

Choose a constant algebraic change of coordinates so the central
matrix lies in the chart of the standard flag. Uniqueness of
the lowering frame in this chart turns invariance of the flag
under point stabilizers into invariance of its matrix entries.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open Filter Set Matrix
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r d : ℕ} {a : Fin r → ℤ}

theorem step_map_aut (σ : ArithmeticAut) (a : Fin r → ℤ) (B : Mat r) (q : ℤ) :
    step a (B.map σ) q = (fun v : Vec r => σ ∘ v) '' step a B q := by
  have he (u : Vec r) : (B.map σ).mulVec (σ ∘ u) = σ ∘ B.mulVec u :=
    funext fun i => (σ.toRingHom.map_mulVec B u i).symm
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    let w := σ.symm ∘ u
    have hw : σ ∘ w = u := funext fun i => σ.apply_symm_apply _
    refine ⟨B.mulVec w, ⟨w, fun i h => ?_, rfl⟩, ?_⟩
    · simp [w, hu i h]
    change σ ∘ B.mulVec w = _
    rw [←he, hw]
  rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨σ ∘ u, fun i h => by simp [hu i h], he u⟩

private theorem frequently_algebraic (B : Mat r) :
    ∃ᶠ C in 𝓝 B, ∀ i j, IsAlgebraic ℚ (C i j) := by
  have h : Dense {z : ℂ | IsAlgebraic ℚ z} := by
    intro z
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨v, hv, ha⟩ := Specialization.algebraic_near z hU
    exact ⟨v, hv, ha⟩
  have h' := dense_pi (univ : Set (Fin r)) (fun _ _ => h)
  have h'' := dense_pi (univ : Set (Fin r)) (fun _ _ => h')
  exact (mem_closure_iff_frequently.mp (h'' B)).mono fun _ hc i j => hc i (mem_univ _) j (mem_univ _)

private theorem algebraic_chart {T : Vec d → Mat r} (a : Fin r → ℤ)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => T t i j) 0) (hn : (T 0).det ≠ 0) :
    ∃ C : Mat r, C.det ≠ 0 ∧ (∀ σ : ArithmeticAut, C.map σ = C) ∧ ∃ F : Vec d → Mat r,
      (∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) ∧
      ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 ∧ (∀ i j, a j ≤ a i → F t i j = (1 : Mat r) i j) ∧
        ∀ q, step a (C * F t) q = step a (T t) q := by
  let L := LowerGauge.sliceCoordinates a 1
  have hL : AnalyticAt ℂ L 1 := LowerGauge.analytic_sliceCoordinates a (C := 1) (by simp)
  have hS := LowerGauge.eventually_sliceCoordinates a (C := (1 : Mat r)) (by simp)
  have ht : Tendsto (fun B : Mat r => B * T 0) (𝓝 (T 0)⁻¹) (𝓝 1) := by
    have hc : Continuous (fun B : Mat r => B * T 0) := by fun_prop
    simpa only [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn)] using hc.tendsto (T 0)⁻¹
  have hdet := (show Continuous (fun B : Mat r => B.det) by fun_prop).continuousAt.eventually_ne (inv_det hn)
  obtain ⟨B, hB, hd, hf, hs⟩ := ((frequently_algebraic (T 0)⁻¹).and_eventually
    (hdet.and (ht.eventually (hL.eventually_analyticAt.and hS.eventually_nhds)))).exists
  have hB' (σ : ArithmeticAut) : B.map σ = B := Matrix.ext fun i j => σ.fix (hB i j)
  have hc (σ : ArithmeticAut) : (B⁻¹).map σ = B⁻¹ := by
    have ke : B * (B⁻¹).map σ = 1 := by
      calc
        _ = (B * B⁻¹).map σ := by rw [map_mul_mat, hB']
        _ = 1 := by rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.map_one _ (map_zero σ) (map_one σ)]
    rw [←nonsing_inv_mul_cancel_left B ((B⁻¹).map σ) (isUnit_iff_ne_zero.mpr hd), ke, mul_one]
  let S := fun t => B * T t
  have hS : AnalyticAt ℂ S 0 := analyticAt_pi_iff.mpr fun i =>
    analyticAt_pi_iff.mpr (analytic_mul_frame (A := fun _ => B) (fun _ _ => analyticAt_const) ha i)
  have hF : AnalyticAt ℂ (L ∘ S) 0 := hf.comp_of_eq hS rfl
  refine ⟨B⁻¹, inv_det hd, hc, L ∘ S, fun i => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hF i), ?_⟩
  filter_upwards [hS.continuousAt.tendsto.eventually hs] with t ht
  refine ⟨ht.1, ht.2.1, fun q => ?_⟩
  have he : step a ((L ∘ S) t) q = step a (B * T t) q := by simpa only [one_mul] using ht.2.2 q
  rw [step_mul, he, ←step_mul, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]

theorem regular_flag {T : Vec d → Mat r} {b : Vec d}
    (ha : ∀ i j, AnalyticAt ℂ (fun t => T t i j) 0) (hn : (T 0).det ≠ 0)
    (hf : ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, σ ∘ (b+t) = b+t → ∀ q,
      step a (T t) q = step a ((T t).map σ) q) :
    ∃ D : Vec d → Mat r, (D 0).det ≠ 0 ∧
      (∀ i j, RegularOverAlgebraics (fun t => b+t) (fun t => D t i j)) ∧
      ∀ᶠ t in 𝓝 0, ∀ q, step a (D t) q = step a (T t) q := by
  obtain ⟨C, hc, hc', F, hF, he⟩ := algebraic_chart a ha hn
  let D := fun t => C * F t
  refine ⟨D, mul_det hc he.self_of_nhds.1, ?_, he.mono fun _ h => h.2.2⟩
  intro i j
  apply regular_offset (analytic_mul_frame (A := fun _ => C) (fun _ _ => analyticAt_const) hF i j)
  filter_upwards [he, hf] with t ht hs σ hσ
  have hl (i j : Fin r) (hij : a j ≤ a i) : (F t).map σ i j = (1 : Mat r) i j := by
    change σ (F t i j) = _
    rw [ht.2.1 i j hij]
    simp [Matrix.one_apply, apply_ite]
  have hg : (F t).map σ = F t := by
    apply LowerGauge.eq_of_lower_step_eq hc (map_det ht.1) ht.1 hl ht.2.1
    intro q
    rw [←hc' σ, ←map_mul_mat, hc' σ, step_map_aut, ht.2.2, ←step_map_aut, ←hs σ hσ]
  have hk : (D t).map σ = D t := by unfold D; rw [map_mul_mat, hc', hg]
  exact congrArg (fun U : Mat r => U i j) hk

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Arithmetic patches in unadapted coordinates

An analytic frame may have an arithmetic connection even when
its columns are unrelated to the Hodge labels. In its coordinates
we choose a regular basis of the filtration, independently of
the connection. Both constructions need only comparisons by
automorphisms fixing the unshifted point.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open AffinePrincipal Matrix Filter
open scoped Topology
open private affine_regular from ZilberPink.Recenter.Patch
noncomputable section

variable {r d m : ℕ} {p : PrimeChart.Pol d} {A : Vec d → Mat r}

/-- The columns of A D, in order of the Hodge labels, span the
filtration. The change to horizontal coordinates uses A alone. -/
theorem patch_of_filtered_system (hp : p ≠ 0) (V : Variation (obj p hp).M r) (x : (obj p hp).X)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hn : (A 0).det ≠ 0)
    (D : Vec d → Mat r) (hd : (D 0).det ≠ 0)
    (hD : ∀ i j, RegularOverAlgebraics (fun t => (back p x).val + t) (fun t => D t i j))
    (hf : ∀ᶠ t in 𝓝 0, ∀ q, step V.label (A t * D t) q = step V.label (V.H x (shift x t)) q)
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
  let T := fun t => S t * D (u t)
  have hD' (i j) : RegularOverAlgebraics w (fun t => D (u t) i j) := by
    apply (hD i j).pullback hw.continuousAt hu
    simpa only [u, b, add_sub_cancel] using hg
  have hT (i j) : AnalyticAt ℂ (fun t => T t i j) 0 :=
    analytic_mul_frame hS (fun i j => (hD' i j).analyticAt hw) i j
  have ht : (T 0).det ≠ 0 := by unfold T; rw [hu₀, det_mul]; exact mul_ne_zero hS₀ hd
  have hSf : HorizontalFrame V.label (V.H x ∘ L.g) T := by
    refine V.horizontalFrame_of_flags L.plot (L.center.symm ▸ V.covers x) hT ?_
    filter_upwards [(analytic_det_frame hT).continuousAt.eventually_ne ht, hu.eventually hf] with t ht hk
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
  have hflag (i j : Fin r) : RegularOverAlgebraics w (fun t => (c t * T t) i j) := by
    refine (hD' i j).congr ?_
    filter_upwards [hcs] with t ht
    simp only [T, ←mul_assoc, ht, one_mul]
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
  exact ⟨⟨x, V.covers x, T, hSf, c, hc, hc₀, ⟨B, hflag, hB, hhor⟩⟩, rfl, fun _ => rfl⟩

/-- Compatibility with the stabilizer of each nearby point suffices
for arithmetic descent. No comparison of derivatives of the flag,
nor a separate invertibility condition on E, is needed. -/
theorem patch_of_stabilizer (hp : p ≠ 0) (V : Variation (obj p hp).M r) (x : (obj p hp).X)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hn : (A 0).det ≠ 0)
    (hf : ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, σ ∘ ((back p x).val+t) = (back p x).val+t →
      ∃ E : Mat r, A t = E * (A t).map σ ∧
        (∀ v, derivativeAt A t (σ ∘ v) = E * (derivativeAt A t v).map σ) ∧
        ∀ q, step V.label (V.H x (shift x t)) q = step V.label (E * (V.H x (shift x t)).map σ) q)
    (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m) :
    ∃ D : V.ArithmeticPatch L, D.i = x ∧ ∀ t, D.c t = (A ((back p (L.g t)).val - (back p x).val))⁻¹ := by
  have hdet := (analytic_det_frame ha).continuousAt.eventually_ne hn
  obtain ⟨F, hF⟩ := V.transversality x d (shift x) (plot_shift x)
    ((near_iff_shift x _).mp (V.openPatch _ _ (V.covers _)))
  let T := fun t => (A t)⁻¹ * F t
  have hT (i j) : AnalyticAt ℂ (fun t => T t i j) 0 :=
    analytic_mul_frame (analytic_inverse_frame ha hn) hF.analytic i j
  have ht : (T 0).det ≠ 0 := mul_det (inv_det hn) hF.flags.self_of_nhds.1
  have hat : ∀ᶠ t in 𝓝 0, ∀ q, step V.label (A t * T t) q = step V.label (V.H x (shift x t)) q := by
    filter_upwards [hdet, hF.flags] with t hd he q
    rw [show A t * T t = F t from mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]
    exact he.2 q
  have hs : ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, σ ∘ ((back p x).val+t) = (back p x).val+t →
      ∀ q, step V.label (T t) q = step V.label ((T t).map σ) q := by
    filter_upwards [hf, hdet, hat] with t hf hn ht σ hσ q
    obtain ⟨E, he, _, hg⟩ := hf σ hσ
    apply step_cancel hn
    calc
      _ = step V.label (V.H x (shift x t)) q := ht q
      _ = step V.label (E * (V.H x (shift x t)).map σ) q := hg q
      _ = step V.label (E * (A t * T t).map σ) q := by rw [step_mul, step_mul, step_map_aut, step_map_aut, ht]
      _ = _ := by rw [map_mul_mat, ←mul_assoc, ←he]
  obtain ⟨D, hd, hD, hstep⟩ := regular_flag hT ht hs
  have hF' : ∀ᶠ t in 𝓝 0, ∀ q, step V.label (A t * D t) q = step V.label (V.H x (shift x t)) q := by
    filter_upwards [hat, hstep] with t ht he q
    rw [step_mul, he, ←step_mul, ht]
  let Γ := fun t k => (A t)⁻¹ * derivativeAt A t (Pi.single k 1)
  have hg (t : Vec d) (h : (A t).det ≠ 0) (k : Fin d) :
      A t * Γ t k = derivativeAt A t (Pi.single k 1) :=
    mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr h)
  have hΓ (k i j) : RegularOverAlgebraics (fun t => (back p x).val+t) (fun t => Γ t k i j) := by
    let v : Vec d := Pi.single k 1
    have hv (a b : Fin r) : AnalyticAt ℂ (fun t => derivativeAt A t v a b) 0 :=
      ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ha a b).fderiv
    apply regular_offset (analytic_mul_frame (analytic_inverse_frame ha hn) hv i j)
    filter_upwards [hf, hdet] with t hf hn σ hσ
    obtain ⟨E, he, he', _⟩ := hf σ hσ
    have hv' : σ ∘ v = v := by ext; simp [v, Pi.single_apply, apply_ite]
    have hh : A t * (Γ t k).map σ = A t * Γ t k := by
      calc
        _ = E * (A t * Γ t k).map σ := by rw [map_mul_mat σ (A t) (Γ t k), ←mul_assoc E, ←he]
        _ = E * (derivativeAt A t v).map σ := by rw [hg t hn]
        _ = _ := by rw [←he', hv', hg t hn]
    have heq : (Γ t k).map σ = Γ t k := by
      have h := congrArg (fun M : Mat r => (A t)⁻¹ * M) hh
      simpa only [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn)] using h
    exact congrArg (fun M : Mat r => M i j) heq
  apply patch_of_filtered_system hp V x ha hn D hd hD hF' Γ hΓ _ L
  filter_upwards [hdet] with t ht v
  have hv : v = ∑ k, v k • Pi.single k (1 : ℂ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, hg t ht]

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Arithmetic descent of a bilinear operation

In the inverse frame supplied by the arithmetic patch, the
coefficients of a bilinear operation are fixed by every point
stabilizer that intertwines the operation. Regularity descends
in the same affine coordinates as the connection and the flag.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open AffinePrincipal Matrix Filter PlaneVariation
open scoped Topology Matrix.Norms.Elementwise
open private affine_regular from ZilberPink.Recenter.Patch
noncomputable section

variable {r d m : ℕ} {p : PrimeChart.Pol d} {J : Operation r}

/-- Regularity over the algebraic numbers of the structure
constants in the de Rham coordinates of the patch. -/
def RegularBracket {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x m}
    (D : V.ArithmeticPatch L) (J : Operation r) : Prop :=
  ∀ i j k, RegularOverAlgebraics (M.chart L.j ∘ L.g)
    (fun t => (D.c t * J ((D.c t)⁻¹.col i) * (D.c t)⁻¹) j k)

private theorem bracket_fixed {σ : ArithmeticAut} {A E : Mat r}
    (hn : A.det ≠ 0) (he : A = E * A.map σ) (hj : Intertwines σ J J E) (i j k : Fin r) :
    σ ((A⁻¹ * J (A.col i) * A) j k) = (A⁻¹ * J (A.col i) * A) j k := by
  have hm (v : Vec r) : E.mulVec (σ ∘ A.mulVec v) = A.mulVec (σ ∘ v) := by
    have hv : σ ∘ A.mulVec v = (A.map σ).mulVec (σ ∘ v) :=
      funext fun l => σ.toRingHom.map_mulVec A v l
    rw [hv, mulVec_mulVec, ←he]
  have hc (l : Fin r) : E.mulVec (σ ∘ A.col l) = A.col l := by
    have hv : σ ∘ (Pi.single l 1 : Vec r) = Pi.single l 1 := by ext; simp [Pi.single_apply, apply_ite]
    simpa only [hv, mulVec_single_one] using hm (Pi.single l 1)
  let B := A⁻¹ * J (A.col i) * A
  have hb : A.mulVec (B.col k) = (J (A.col i)).mulVec (A.col k) := by
    change (A * B).col k = (J (A.col i) * A).col k
    unfold B
    rw [mul_assoc A⁻¹, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn)]
  have ht : A.mulVec (σ ∘ B.col k) = A.mulVec (B.col k) := by rw [←hm, hb, hj, hc, hc]
  have h := congrArg (fun w : Vec r => A⁻¹.mulVec w) ht
  simp only [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn), one_mulVec] at h
  exact congrFun h j

theorem framed_patch_of_stabilizer (hp : p ≠ 0) (V : Variation (obj p hp).M r) (x : (obj p hp).X)
    {A : Vec d → Mat r} (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hn : (A 0).det ≠ 0)
    (hf : ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, σ ∘ ((back p x).val+t) = (back p x).val+t →
      ∃ E : Mat r, Intertwines σ J J E ∧ A t = E * (A t).map σ ∧
        (∀ v, derivativeAt A t (σ ∘ v) = E * (derivativeAt A t v).map σ) ∧
        ∀ q, step V.label (V.H x (shift x t)) q = step V.label (E * (V.H x (shift x t)).map σ) q)
    (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m) :
    ∃ D : V.ArithmeticPatch L, D.i = x ∧ RegularBracket D J ∧
      ∀ t, D.c t = (A (difference x (L.g t)))⁻¹ := by
  obtain ⟨D, hD, hc⟩ := patch_of_stabilizer hp V x ha hn
    (hf.mono fun _ h σ hσ => (h σ hσ).imp fun E h => h.2) L
  refine ⟨D, hD, fun i j k => ?_, hc⟩
  let w := (model p).chart L.j ∘ L.g
  let g : Vec m → Vec d := fun t => (back p (L.g t)).val
  let b := (back p x).val
  let u := fun t => g t - b
  have hw : AnalyticAt ℂ w 0 := L.plot.analytic_chart L.chart.self_of_nhds
  have hg (l) : RegularOverAlgebraics w (fun t => g t l) := affine_regular hp L l
  have hu₀ : u 0 = 0 := by simp only [u, g, L.center, b, sub_self]
  have hua : AnalyticAt ℂ u 0 := (analyticAt_pi_iff.mpr fun l => (hg l).analyticAt hw).sub analyticAt_const
  have hu : Tendsto u (𝓝 0) (𝓝 0) := hu₀ ▸ hua.continuousAt.tendsto
  let f := fun t => ((A t)⁻¹ * J ((A t).col i) * A t) j k
  have hdet := (analytic_det_frame ha).continuousAt.eventually_ne hn
  have hcol : AnalyticAt ℂ (fun t => (A t).col i) 0 := analyticAt_pi_iff.mpr fun l => ha l i
  have hJ : AnalyticAt ℂ (fun t => J ((A t).col i)) 0 :=
    (J.toContinuousLinearMap.analyticAt _).comp hcol
  have hfa : AnalyticAt ℂ f 0 := analytic_mul_frame
    (analytic_mul_frame (analytic_inverse_frame ha hn) (fun l => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hJ l))) ha j k
  have hr : RegularOverAlgebraics (fun t => b+t) f := by
    apply regular_offset hfa
    filter_upwards [hf, hdet] with t hf hd σ hσ
    obtain ⟨E, hj, he, _⟩ := hf σ hσ
    exact bracket_fixed hd he hj i j k
  have hpull : RegularOverAlgebraics w (fun t => f (u t)) := by
    apply hr.pullback hw.continuousAt hu
    simpa only [u, add_sub_cancel] using hg
  refine hpull.congr ?_
  filter_upwards [hu.eventually hdet] with t ht
  rw [show D.c t = (A (u t))⁻¹ from hc t, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)]

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Arithmetic comparisons in one flat marking

At a nearby point the change of marking is transport along a path
and therefore preserves every flat operation. The two analytic
frames use this marking throughout a neighborhood of that point.
The field automorphism is applied to Taylor coefficients only.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open Filter Matrix AffinePrincipal PlaneVariation
open scoped Topology
noncomputable section

variable {r d : ℕ} {p : PrimeChart.Pol d} {J : Operation r}

private theorem rayJet_left (B : Mat r) {F : Vec d → Mat r}
    (ha : ∀ i j, AnalyticAt ℂ (fun u => F u i j) 0) (v : Vec d) (i j : Fin r) (l : ℕ) :
    rayJet (fun u => B * F u) v i j l = ∑ k, B i k * rayJet F v k j l := by
  have hs (k) : AnalyticAt ℂ (fun s : ℂ => B i k * F (s • v) k j) 0 :=
    analyticAt_const.mul ((ha k j).comp_of_eq (analyticAt_id.smul analyticAt_const) (zero_smul _ _))
  change iteratedDeriv l (fun s : ℂ => ∑ k, B i k * F (s • v) k j) 0 = _
  rw [iteratedDeriv_fun_sum (fun k _ => (hs k).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field, rayJet]

private theorem rational_fixed (e : RationalChange r) (σ : ArithmeticAut) : e.l.map σ = e.l := by
  ext i j
  obtain ⟨q, hq⟩ := e.l_rat i j
  change σ (e.l i j) = e.l i j
  rw [←hq, map_ratCast]

private theorem intertwines_change {σ : ArithmeticAut} {A : Mat r} (he : Intertwines σ J J A)
    (e : RationalChange r) (hj : J.Invariant e) : Intertwines σ J J (e.l * A * e.v) := by
  have hb (u v : Vec r) :
      (J (e.l.mulVec u)).mulVec (e.l.mulVec v) = e.l.mulVec ((J u).mulVec v) := by
    rw [mulVec_mulVec, hj, ←mulVec_mulVec]
  have hm (u : Vec r) :
      (e.l * A * e.v).mulVec (σ ∘ e.l.mulVec u) = e.l.mulVec (A.mulVec (σ ∘ u)) := by
    have hu : σ ∘ e.l.mulVec u = (e.l.map σ).mulVec (σ ∘ u) :=
      funext fun i => σ.toRingHom.map_mulVec _ _ i
    rw [hu, rational_fixed, mulVec_mulVec, mul_assoc, e.vl, mul_one, mulVec_mulVec]
  have h (u v : Vec r) :
      (e.l * A * e.v).mulVec (σ ∘ (J (e.l.mulVec u)).mulVec (e.l.mulVec v)) =
        (J ((e.l * A * e.v).mulVec (σ ∘ e.l.mulVec u))).mulVec ((e.l * A * e.v).mulVec (σ ∘ e.l.mulVec v)) := by
    rw [hb, hm, hm, hm, he, hb]
  intro u v
  have h' (t : Vec r) : e.l.mulVec (e.v.mulVec t) = t := by rw [mulVec_mulVec, e.lv, one_mulVec]
  simpa only [h'] using h (e.v.mulVec u) (e.v.mulVec v)

/-- The lattice matrix sending coordinates at j to coordinates at i,
evaluated at y. We use this matrix only on an overlap. -/
def mark (V : Variation (model p) r) (i j y : part p) : Mat r :=
  (V.change i j y).map (Int.castRingHom ℂ)

/-- Write an endomorphism in the marking at x. -/
def remark (V : Variation (model p) r) (x y : part p) (E : Mat r) :=
  mark V x y y * E * mark V y x y

/-- Choose the comparisons at fixed points once for all charts. -/
theorem ComparesWith.stabilizers {V : Variation (model p) r} (h : ComparesWith V J) :
    ∃ f : part p → ArithmeticAut → Mat r, ∀ y (σ : ArithmeticAut), σ ∘ (back p y).val = (back p y).val →
      (f y σ).det ≠ 0 ∧ Intertwines σ J J (f y σ) ∧ Matches V y V y σ (f y σ) := by
  classical
  have ht (y : part p) (σ : ArithmeticAut) :
      ∃ A : Mat r, σ ∘ (back p y).val = (back p y).val →
        A.det ≠ 0 ∧ Intertwines σ J J A ∧ Matches V y V y σ A := by
    by_cases he : σ ∘ (back p y).val = (back p y).val
    · obtain ⟨A, hA⟩ := h σ y y he.symm
      exact ⟨A, fun _ => hA⟩
    exact ⟨1, fun hy => (he hy).elim⟩
  choose f hf using ht
  exact ⟨f, hf⟩

/-- Work in the marking at x, even when the point fixed by the
automorphism is the translate by t. -/
theorem nearby_covariance (hp : p ≠ 0) (V : Variation (obj p hp).M r) (x : (obj p hp).X)
    (hJ : J.Flat V) {f : part p → ArithmeticAut → Mat r}
    (h : ∀ y (σ : ArithmeticAut), σ ∘ (back p y).val = (back p y).val →
      (f y σ).det ≠ 0 ∧ Intertwines σ J J (f y σ) ∧ Matches V y V y σ (f y σ)) :
    ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, σ ∘ ((back p x).val+t) = (back p x).val+t →
      let E := remark V x (shift x t) (f (shift x t) σ)
      E.det ≠ 0 ∧ Intertwines σ J J E ∧
        (∀ q, step V.label (V.H x (shift x t)) q = step V.label (E * (V.H x (shift x t)).map σ) q) ∧
        ∃ G H : Vec d → Mat r,
          (∀ i j, AnalyticAt ℂ (fun u => G u i j) 0) ∧ (∀ i j, AnalyticAt ℂ (fun u => H u i j) 0) ∧
          (∀ᶠ u in 𝓝 0, (G u).det ≠ 0 ∧ (H u).det ≠ 0 ∧ ∀ q,
            step V.label (G u) q = step V.label (V.H x (shift x (t+u))) q ∧
            step V.label (E * H u) q = step V.label (G u) q) ∧
          ∀ v i j l, σ (rayJet G v i j l) = rayJet H (σ ∘ v) i j l := by
  have hnear := (near_iff_shift x _).mp (V.open_connectedPatch (obj p hp).smooth x x (V.mem_connectedPatch x))
  filter_upwards [(back_shift x).eventually_nhds, hnear] with t ht hx σ hσ
  let y := shift x t
  have hy : (back p y).val = (back p x).val+t := ht.self_of_nhds
  let A := f y σ
  obtain ⟨ha, hj, hm⟩ := h y σ (by rw [hy, hσ])
  let C := V.H y y
  have hc : C.det ≠ 0 := (V.polarized y y (V.covers y)).basis
  obtain ⟨U, hu⟩ := exists_normalized V y hc (fun _ => rfl)
  obtain ⟨W, hw, hk⟩ := hm C U hu
  have hyx : y ∈ V.patch x := V.connectedPatch_subset x hx
  let e := V.transition hyx (V.covers y)
  obtain ⟨γ, hγ⟩ := V.exists_transition_path hx (V.mem_connectedPatch y)
  have he : J.Invariant e := by have h := hJ γ; rwa [hγ] at h
  let E := e.l * A * e.v
  let B := e.l * C
  let G := fun u => B * U u
  let H := fun u => B.map σ * W u
  have hd : B.det ≠ 0 := mul_det e.det_left_ne_zero hc
  have hah : E * B.map σ = e.l * (A * C.map σ) := by
    unfold E B
    rw [map_mul_mat, rational_fixed, mul_assoc, ←mul_assoc e.v, e.vl, one_mul, mul_assoc]
  have hG (i j) : AnalyticAt ℂ (fun u => G u i j) 0 :=
    analytic_mul_frame (A := fun _ => B) (fun _ _ => analyticAt_const) hu.analytic i j
  have hH (i j) : AnalyticAt ℂ (fun u => H u i j) 0 :=
    analytic_mul_frame (A := fun _ => B.map σ) (fun _ _ => analyticAt_const) hw.analytic i j
  have hs : ∀ᶠ u in 𝓝 0, shift x (t+u) = shift y u := by
    have hu : Tendsto (fun u : Vec d => t+u) (𝓝 0) (𝓝 t) := by simpa using (continuous_const_add t).tendsto 0
    filter_upwards [hu.eventually ht, back_shift y] with u ht hu
    have he : back p (shift x (t+u)) = back p (shift y u) := Subtype.ext (by rw [ht, hu, hy, add_assoc])
    simpa only [into_back] using congrArg (into p) he
  have hpatch := (V.openPatch x y hyx).and
    ((V.openPatch y y (V.covers y)).and (V.locallyConstant x y y hyx (V.covers y)))
  have hf : ∀ᶠ u in 𝓝 0, (G u).det ≠ 0 ∧ (H u).det ≠ 0 ∧ ∀ q,
      step V.label (G u) q = step V.label (V.H x (shift x (t+u))) q ∧
      step V.label (E * H u) q = step V.label (G u) q := by
    filter_upwards [hu.flags, hw.flags, hs, (near_iff_shift y _).mp hpatch] with u hu hw hs hq
    have he' : (V.transition hq.1 hq.2.1).l = e.l := congrArg (fun L => L.map (Int.castRingHom ℂ)) hq.2.2
    refine ⟨mul_det hd hu.1, mul_det (map_det hd) hw.1, fun q => ?_⟩
    have hgu : step V.label (G u) q = e.l.mulVec '' step V.label (V.H y (shift y u)) q := by
      unfold G B
      rw [mul_assoc, step_mul, hu.2.2]
    constructor
    · rw [hgu, hs, ←he']
      exact V.transition_step hq.1 hq.2.1 q
    rw [hgu, show H u = B.map σ * W u from rfl, ←mul_assoc, hah, mul_assoc, step_mul, hw.2.2]
  refine ⟨mul_det (mul_det e.det_left_ne_zero ha) e.reverse.det_left_ne_zero,
    intertwines_change hj e he, ?_, G, H, hG, hH, hf, ?_⟩
  · intro q
    have h₀ := hf.self_of_nhds.2.2 q
    simp only [G, H, hu.zero, hw.zero, mul_one, add_zero] at h₀
    rw [step_mul, step_map_aut, ←h₀.1, ←step_map_aut, ←step_mul]
    exact h₀.2.symm
  intro v i j l
  unfold G H
  rw [rayJet_left _ hu.analytic, rayJet_left _ hw.analytic, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, hk]; rfl

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Arithmetic patches from linear measurements

Injectivity at the center gives a fixed square minor of the
measurement matrix that stays invertible nearby. Its inverse
is a frame. Comparisons of the values and differentials of
the measurements give the corresponding comparisons of this
frame, including when the rank is zero.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open AffinePrincipal Matrix Filter PlaneVariation
open scoped Topology
noncomputable section

variable {r d m : ℕ} {p : PrimeChart.Pol d}

private theorem inverse_comparison {B : Vec d → Mat r} {σ : ArithmeticAut} {E : Mat r}
    (hn : (B 0).det ≠ 0)
    (h : ∀ i j, Normalize.Pair σ.toRingEquiv (fun u => B u i j) (fun u => (B u * E) i j)) :
    let A := fun u => (B u)⁻¹
    A 0 = E * (A 0).map σ ∧
      ∀ v, derivativeAt A 0 (σ ∘ v) = E * (derivativeAt A 0 v).map σ := by
  let A := fun u => (B u)⁻¹
  have hd : (B 0 * E).det ≠ 0 := Normalize.Pair.det_ne_zero (D := fun u => B u * E) h hn
  have he : E.det ≠ 0 := by rw [det_mul] at hd; exact right_ne_zero_of_mul hd
  have hp (i j) : Normalize.Pair σ.toRingEquiv (fun u => A u i j) (fun u => (E⁻¹ * A u) i j) := by
    simpa only [Matrix.mul_inv_rev] using Normalize.Pair.inverse (D := fun u => B u * E) h hn i j
  have h₀ : (A 0).map σ = E⁻¹ * A 0 := Matrix.ext fun i j => (hp i j).value
  change A 0 = _ ∧ ∀ v, derivativeAt A 0 (σ ∘ v) = E * (derivativeAt A 0 v).map σ
  refine ⟨by rw [h₀, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr he)], fun v => ?_⟩
  have hv : (derivativeAt A 0 v).map σ = derivativeAt (fun u => E⁻¹ * A u) 0 (σ ∘ v) :=
    Matrix.ext fun i j => (hp i j).slope v
  have hz : derivativeAt (fun _ : Vec d => E⁻¹) 0 (σ ∘ v) = 0 := by ext; simp [derivativeAt]
  rw [hv, derivativeAt_mul (c := fun _ => E⁻¹) (fun _ _ => differentiableAt_const _)
    (fun i j => (hp i j).left.differentiableAt), hz, zero_mul, add_zero,
    mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr he)]

/-- The selected inverse frame uses the same point comparison in
every flat marking. The patches on every plot use this frame. -/
structure ComparedFrame {hp : p ≠ 0} (V : Variation (obj p hp).M r) (J : Operation r)
    (f : part p → ArithmeticAut → Mat r) (x : (obj p hp).X) (A : Vec d → Mat r) : Prop where
  analytic : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0
  det : (A 0).det ≠ 0
  comparison : ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, σ ∘ ((back p x).val+t) = (back p x).val+t →
    let y := shift x t
    A t = remark V x y (f y σ) * (A t).map σ
  patch : ∀ (m : ℕ) (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m),
    ∃ D : V.ArithmeticPatch L, D.i = x ∧ RegularBracket D J ∧
      ∀ t, D.c t = (A (difference x (L.g t)))⁻¹

theorem compared_frame_of_measurements (hp : p ≠ 0) (V : Variation (obj p hp).M r) (x : (obj p hp).X)
    {J : Operation r} {f : part p → ArithmeticAut → Mat r}
    {ι : Type} [Fintype ι] (C : Vec d → Vec r →ₗ[ℂ] (ι → ℂ))
    (ha : ∀ v i, AnalyticAt ℂ (fun t => C t v i) 0) (hi : Function.Injective (C 0))
    (h : ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, σ ∘ ((back p x).val+t) = (back p x).val+t →
      let E := remark V x (shift x t) (f (shift x t) σ)
      Intertwines σ J J E ∧
        (∀ q, step V.label (V.H x (shift x t)) q = step V.label (E * (V.H x (shift x t)).map σ) q) ∧
        ∀ v i, Normalize.Pair σ.toRingEquiv (fun u => C (t+u) v i)
          (fun u => C (t+u) (E.mulVec (σ ∘ v)) i)) :
    ∃ A, ComparedFrame (hp := hp) V J f x A := by
  classical
  let M := fun t => LinearMap.toMatrix' (C t)
  have hM : LinearIndependent ℂ (M 0).col := by
    apply mulVec_injective_iff.mp
    intro u v he
    apply hi
    simpa only [M, LinearMap.toMatrix'_mulVec] using he
  obtain ⟨s, hs⟩ : ∃ s, Plucker.minors (M 0) s ≠ 0 := by
    by_contra! hz
    exact Plucker.minors_ne_zero hM (funext hz)
  let B := fun t => (M t).submatrix s id
  have hn : (B 0).det ≠ 0 := hs
  have hb (i j) : AnalyticAt ℂ (fun t => B t i j) 0 := ha (Pi.single j 1) (s i)
  let A := fun t => (B t)⁻¹
  have hA := analytic_inverse_frame hb hn
  have hf : ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, σ ∘ ((back p x).val+t) = (back p x).val+t →
      let E := remark V x (shift x t) (f (shift x t) σ)
      Intertwines σ J J E ∧ A t = E * (A t).map σ ∧
        (∀ v, derivativeAt A t (σ ∘ v) = E * (derivativeAt A t v).map σ) ∧
        ∀ q, step V.label (V.H x (shift x t)) q = step V.label (E * (V.H x (shift x t)).map σ) q := by
    filter_upwards [h, (analytic_det_frame hb).continuousAt.eventually_ne hn] with t ht hn σ hσ
    let E := remark V x (shift x t) (f (shift x t) σ)
    obtain ⟨hJ, he, hc⟩ := ht σ hσ
    have hh (i j) : Normalize.Pair σ.toRingEquiv (fun u => B (t+u) i j)
        (fun u => (B (t+u) * E) i j) := by
      have hv : σ ∘ (Pi.single j 1 : Vec r) = Pi.single j 1 := by ext; simp [Pi.single_apply, apply_ite]
      refine (hc (Pi.single j 1) (s i)).congr (.of_forall fun _ => rfl) (.of_forall fun u => ?_)
      rw [hv, mulVec_single_one]
      exact congrFun (LinearMap.toMatrix'_mulVec (C (t+u)) (E.col j)).symm (s i)
    obtain ⟨hv, hd⟩ := inverse_comparison (B := fun u => B (t+u)) (by simpa using hn) hh
    refine ⟨hJ, by simpa only [add_zero] using hv, fun v => ?_, he⟩
    have hd' : derivativeAt (fun u => A (t+u)) 0 (σ ∘ v) =
        E * (derivativeAt (fun u => A (t+u)) 0 v).map σ := hd v
    simpa only [derivativeAt_shift, add_zero] using hd'
  refine ⟨A, hA, inv_det hn, hf.mono fun _ ht σ hσ => (ht σ hσ).2.1, fun _ L => ?_⟩
  exact framed_patch_of_stabilizer hp V x (A := A) hA (inv_det hn)
    (hf.mono fun _ ht σ hσ => ⟨_, ht σ hσ⟩) L

end
end ZilberPink.Coordinates.FlagJets.Recenter
