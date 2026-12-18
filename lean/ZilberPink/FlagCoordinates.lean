import ZilberPink.VariationGauge
import ZilberPink.PeriodRank
import ZilberPink.GermAnalytic
import ZilberPink.HodgeLocus
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Coordinates for the marked period map

We use the entries of a unipotent lowering gauge relative to the
splitting at the center. Its differential computes the full flag
rank even at nearby points, where the gauge need not be the identity.
-/

namespace ZilberPink.Coordinates

open Filter Module
open scoped Topology

namespace LowerGauge

variable {d r : ℕ} {a : Fin r → ℤ} {C : Mat r}

/-- Right multiplication by a lowering unipotent matrix leaves the
first nonzero weight block of each row unchanged. -/
private theorem eq_zero_of_mul_lower {W T : Mat r}
    (hu : ∀ i j, a i < a j → W i j = 0)
    (hl : ∀ i j, a j ≤ a i → T i j = (1 : Mat r) i j)
    (hz : ∀ i j, a j ≤ a i → (W * T) i j = 0) : W = 0 := by
  classical
  ext i k
  change W i k = 0
  by_contra hk
  let S := Finset.univ.filter fun j => W i j ≠ 0
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image a ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hn := (Finset.mem_filter.mp hj).2
  have hij : a j ≤ a i := le_of_not_gt fun h => hn (hu i j h)
  have he : (W * T) i j = (W * 1) i j := by
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : W i l = 0
    · rw [h, zero_mul, zero_mul]
    · rw [hl l j (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩))]
  rw [mul_one, hz i j hij] at he
  exact hn he.symm

/-- Lowering coordinates distinguish flags. -/
theorem eq_of_step_eq {S T : Mat r} (hC : C.det ≠ 0) (hS : S.det ≠ 0) (hT : T.det ≠ 0)
    (hs : ∀ i j, a j ≤ a i → S i j = (1 : Mat r) i j)
    (ht : ∀ i j, a j ≤ a i → T i j = (1 : Mat r) i j)
    (he : ∀ p, step a (C * S⁻¹) p = step a (C * T⁻¹) p) : S = T := by
  have huS := isUnit_iff_ne_zero.mpr hS
  have huT := isUnit_iff_ne_zero.mpr hT
  have hd : IsUnit (C * S⁻¹).det := by
    rw [Matrix.det_mul]
    exact (isUnit_iff_ne_zero.mpr hC).mul (S.isUnit_nonsing_inv_det huS)
  let W := S * T⁻¹ - 1
  have hu (i j) (h : a i < a j) : W i j = 0 := by
    have hij : i ≠ j := fun e => h.ne (congrArg a e)
    have hm : ((C * S⁻¹)⁻¹ * (C * T⁻¹)) i j = 0 :=
      (mem_step_iff a _ hd _ _).mp ((he _).symm.subset (column_mem_step a _ j)) i h.not_ge
    rw [Matrix.mul_inv_rev, S.nonsing_inv_nonsing_inv huS, mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hC)] at hm
    simp [W, hm, hij]
  have hWT : W * T = S - T := by
    simp only [W, sub_mul, mul_assoc, T.nonsing_inv_mul huT, mul_one, one_mul]
  have hz : W = 0 := eq_zero_of_mul_lower hu ht (by
    intro i j h
    rw [hWT, Matrix.sub_apply, hs i j h, ht i j h, sub_self])
  rw [hz, zero_mul] at hWT
  exact sub_eq_zero.mp hWT.symm

variable {R : Vec d → Mat r}

/-- The flag derivative of the inverse frame vanishes precisely
when every entry of the lowering gauge has zero derivative. -/
theorem tangent_eq_zero_iff (hC : C.det ≠ 0)
    (hr : ∀ i j, AnalyticAt ℂ (fun t => R t i j) 0)
    (hm : ∀ᶠ t in 𝓝 0, (R t).det ≠ 0 ∧ ∀ i j, a j ≤ a i → R t i j = (1 : Mat r) i j)
    (v : Vec d) : tangent R v = 0 ↔ v ∈ flagKernel a (fun t => C * (R t)⁻¹) := by
  let E := fun t => C * (R t)⁻¹
  have hu := isUnit_iff_ne_zero.mpr hm.self_of_nhds.1
  have hE : ∀ i j, AnalyticAt ℂ (fun t => E t i j) 0 :=
    analytic_mul_frame (A := fun _ => C) (fun _ _ => analyticAt_const)
      (analytic_inverse_frame hr hu.ne_zero)
  have hd : IsUnit (E 0).det := by
    rw [show E 0 = C * (R 0)⁻¹ from rfl, Matrix.det_mul]
    exact (isUnit_iff_ne_zero.mpr hC).mul ((R 0).isUnit_nonsing_inv_det hu)
  have he : (fun t => E t * R t) =ᶠ[𝓝 0] (fun _ => C) := by
    filter_upwards [hm] with t ht
    simp only [E, mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht.1), mul_one]
  let W := (E 0)⁻¹ * tangent E v
  have hh : tangent R v + W * R 0 = 0 := by
    have h := tangent_congr_frame he v
    have hc : tangent (fun _ => C) v = 0 := by ext i j; simp [tangent]
    rw [tangent_mul_frame hE hr, hc] at h
    have heq := congrArg (fun T => (E 0)⁻¹ * T) h
    simpa only [mul_add, ← mul_assoc, Matrix.nonsing_inv_mul _ hd, one_mul, mul_zero] using heq
  constructor
  · intro hv
    rw [hv, zero_add] at hh
    have hw : W = 0 := by
      rw [← mul_one W, ← Matrix.mul_nonsing_inv _ hu, ← mul_assoc, hh, zero_mul]
    intro j
    apply (mem_step_iff a _ hd _ _).mpr
    intro i _
    change W i j = 0
    rw [hw, Matrix.zero_apply]
  · intro hv
    have hupper (i j) (h : a i < a j) : W i j = 0 :=
      (mem_step_iff a _ hd _ _).mp (hv j) i h.not_ge
    have hw : W = 0 := by
      apply eq_zero_of_mul_lower hupper hm.self_of_nhds.2
      intro i j h
      have hc : (fun t => R t i j) =ᶠ[𝓝 0] (fun _ => (1 : Mat r) i j) :=
        hm.mono fun _ ht => ht.2 i j h
      have hz : tangent R v i j = 0 := by
        unfold tangent
        rw [hc.fderiv_eq]
        simp
      have heq := congrArg (fun T : Mat r => T i j) hh
      simpa only [Matrix.add_apply, Matrix.zero_apply, hz, zero_add] using heq
    simpa only [hw, zero_mul, add_zero] using hh

def pack (S : Mat r) : Vec (r * r) :=
  fun k => S (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

@[simp] theorem pack_apply (S : Mat r) (i j : Fin r) : pack S (finProdFinEquiv (i, j)) = S i j := by
  simp only [pack, Equiv.symm_apply_apply]

theorem pack_injective : Function.Injective (pack (r := r)) := by
  intro S T h
  ext i j
  simpa only [pack_apply] using congrFun h (finProdFinEquiv (i, j))

theorem analytic_pack_iff : AnalyticAt ℂ (pack ∘ R) 0 ↔ ∀ i j, AnalyticAt ℂ (fun t => R t i j) 0 := by
  constructor
  · intro h i j
    simpa only [Function.comp_apply, pack_apply] using analyticAt_pi_iff.mp h (finProdFinEquiv (i, j))
  · exact fun h => analyticAt_pi_iff.mpr fun k => h _ _

theorem fderiv_pack (h : AnalyticAt ℂ (pack ∘ R) 0) (v : Vec d) :
    fderiv ℂ (pack ∘ R) 0 v = pack (tangent R v) := by
  funext k
  exact (DFunLike.congr_fun (fderiv_apply h.differentiableAt k) v).symm

theorem rank_eq_flagRank {B : Vec d → Mat r} (hC : C.det ≠ 0)
    (hr : AnalyticAt ℂ (pack ∘ R) 0)
    (hm : ∀ᶠ t in 𝓝 0, (R t).det ≠ 0 ∧ ∀ i j, a j ≤ a i → R t i j = (1 : Mat r) i j)
    (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) (hd : (B 0).det ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, ∀ p, step a (C * (R t)⁻¹) p = step a (B t) p) :
    finrank ℂ (fderiv ℂ (pack ∘ R) 0).toLinearMap.range = flagRank a B := by
  let E := fun t => C * (R t)⁻¹
  have ha := analytic_pack_iff.mp hr
  have hu := isUnit_iff_ne_zero.mpr hm.self_of_nhds.1
  have hE : ∀ i j, AnalyticAt ℂ (fun t => E t i j) 0 :=
    analytic_mul_frame (A := fun _ => C) (fun _ _ => analyticAt_const)
      (analytic_inverse_frame ha hu.ne_zero)
  have hdE : (E 0).det ≠ 0 := by
    rw [show E 0 = C * (R 0)⁻¹ from rfl, Matrix.det_mul]
    exact mul_ne_zero hC ((R 0).isUnit_nonsing_inv_det hu).ne_zero
  have hker := flagKernel_eq hE hdE hb hd he
  let L := (fderiv ℂ (pack ∘ R) 0).toLinearMap
  have hk : L.ker = (flagDerivative a B).ker := by
    ext v
    change fderiv ℂ (pack ∘ R) 0 v = 0 ↔ flagDerivative a B v = 0
    rw [fderiv_pack hr, flagDerivative_eq_zero_iff hd, ← hker, ← tangent_eq_zero_iff hC ha hm]
    exact pack_injective.eq_iff (a := tangent R v) (b := 0)
  have h := L.finrank_range_add_finrank_ker
  rw [hk] at h
  exact Nat.add_right_cancel (h.trans (flagDerivative a B).finrank_range_add_finrank_ker.symm)

end LowerGauge

namespace Variation

open LowerGauge

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {i x : X}

/-- The gauge on a smooth parametrization descends by analytic parameter recovery. -/
theorem exists_germ_lower_gauge (P : M.LocalPlot Set.univ x d) (hi : x ∈ V.patch i) :
    ∃ R : X → Mat r, M.GermAnalytic (pack ∘ R) x ∧ R x = 1 ∧
      M.Near x (fun y => y ∈ V.patch i ∧ (R y).det ≠ 0 ∧
        (∀ j k, V.label k ≤ V.label j → R y j k = (1 : Mat r) j k) ∧
        ∀ p, step V.label (V.H i y) p = step V.label (V.H i x * (R y)⁻¹) p) := by
  have hi' := P.center.symm ▸ hi
  have hg := P.plot.eventually_of_near (V.openPatch i _ hi')
  obtain ⟨T, hT, hz, hm⟩ := V.exists_plot_gauge P.plot hi' rational_GL
    (hg.mono fun _ h => torus_invertible _ _ _ (V.polarized _ _ h).basis)
  rw [P.center] at hm
  let R := T ∘ P.q ∘ M.chart P.j
  have h₀ : R x = 1 := by simp only [R, Function.comp_apply, P.origin, hz]
  have hj := (P.recovers.self (Set.mem_univ x)).1
  have ha : M.GermAnalytic (pack ∘ R) x :=
    ⟨P.j, hj, (pack ∘ T) ∘ P.q, (analytic_pack_iff.mpr hT).comp_of_eq P.analytic P.origin,
      M.near_of_forall _ fun _ => rfl⟩
  have hq : Tendsto P.q (𝓝 (M.chart P.j x)) (𝓝 0) := by
    simpa only [P.origin] using P.analytic.continuousAt.tendsto
  obtain ⟨U, hU, hrec⟩ := P.recovers.in_chart hj
  refine ⟨R, ha, h₀, P.j, hj, _, Filter.inter_mem hU (hq.eventually (hg.and hm)), ?_⟩
  intro y hy h
  have hre := (hrec y hy h.1 (Set.mem_univ y)).2
  obtain ⟨hyi, hdet, hlow, _, he⟩ := h.2
  rw [hre] at hyi he
  exact ⟨hyi, hdet, hlow, he⟩

/-- Fibers of the marked period map agree locally with coordinate
fibers. Their defining map has the full flag rank on every plot
centered sufficiently near the reference point. -/
theorem exists_flag_coordinates_iff (P : M.LocalPlot Set.univ x d) (hi : x ∈ V.patch i) :
    ∃ F : X → Vec (r * r), M.GermAnalytic F x ∧ M.Near x (fun y =>
      (F y = F x ↔ y ∈ V.flagFiber i x) ∧
      ∀ (l : ℕ) (g : Vec l → X) (B : Vec l → Mat r), g 0 = y → M.Plot g →
        HorizontalFrame V.label (V.H i ∘ g) B →
        finrank ℂ (fderiv ℂ (F ∘ g) 0).toLinearMap.range = flagRank V.label B) := by
  obtain ⟨R, ha, _, hm⟩ := V.exists_germ_lower_gauge P hi
  have hC := (V.polarized i _ hi).basis
  refine ⟨pack ∘ R, ha, (ha.near.and hm.near).mono ?_⟩
  rintro y ⟨hay, hmy⟩
  have hx := hm.self
  have hy := hmy.self
  constructor
  · constructor
    · intro he
      have hh : R y = R x := pack_injective he
      refine ⟨hy.1, fun p => ?_⟩
      rw [hy.2.2.2 p, hh, ← hx.2.2.2 p]
    · intro he
      have hh : R y = R x := eq_of_step_eq hC hy.2.1 hx.2.1 hy.2.2.1 hx.2.2.1
        (fun p => (hy.2.2.2 p).symm.trans ((he.2 p).symm.trans (hx.2.2.2 p)))
      exact congrArg pack hh
  · intro l g B he hg hb
    subst y
    have ht := hg.eventually_of_near hmy
    exact rank_eq_flagRank (R := R ∘ g) hC (hay.plot hg)
      (ht.mono fun _ h => ⟨h.2.1, h.2.2.1⟩) hb.analytic hb.flags.self_of_nhds.1
      ((ht.and hb.flags).mono fun _ h p => (h.1.2.2.2 p).symm.trans (h.2.2 p).symm)

theorem exists_flag_coordinates [IrreducibleSpace X] (hs : M.Smooth) (hi : x ∈ V.patch i) :
    ∃ (k : ℕ) (F : X → Vec k), M.GermAnalytic F x ∧ M.Near x (fun y =>
      (F y = F x → y ∈ V.flagFiber i x) ∧
      ∀ (l : ℕ) (g : Vec l → X) (B : Vec l → Mat r), g 0 = y → M.Plot g →
        HorizontalFrame V.label (V.H i ∘ g) B →
        finrank ℂ (fderiv ℂ (F ∘ g) 0).toLinearMap.range = flagRank V.label B) := by
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  obtain ⟨F, ha, hm⟩ := V.exists_flag_coordinates_iff P hi
  exact ⟨r * r, F, ha, hm.mono fun _ h => ⟨h.1.mp, h.2⟩⟩

end Variation
end ZilberPink.Coordinates
