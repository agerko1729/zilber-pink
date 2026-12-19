import ZilberPink.ACIDual
import ZilberPink.IntegralFlags

/-!
# Integral changes of bounded metric distortion

Near any polarized flag one finite list contains
all integral changes of basis that increase real
squared norms by at most a prescribed factor.
-/

namespace ZilberPink.Coordinates.DiskMetric

open Set Filter Matrix
open scoped Topology ComplexOrder

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem finite_near {X : Type*} [TopologicalSpace X] {x : X} {F : X → Mat r}
    (hf : ContinuousAt F x) (hp : (F x).PosDef) (L : ℝ) :
    ∃ K : Finset (RationalChange r), ∀ᶠ y in 𝓝 x, ∀ e : RationalChange r, e.integral →
      (∀ v, star v = v → MetricCompact.quadratic (F y) (e.l.mulVec v) ≤ L * MetricCompact.quadratic (F y) v) →
      e ∈ K := by
  classical
  have hc (j : Fin r) : ∃ K : Finset (Vec r), ∀ᶠ y in 𝓝 x, ∀ e : RationalChange r, e.integral →
      MetricCompact.quadratic (F y) (e.l.col j) ≤ L * MetricCompact.quadratic (F y) (Pi.single j 1) →
      e.l.col j ∈ K := by
    let v : Vec r := Pi.single j 1
    let b := L * MetricCompact.quadratic (F x) v + 1
    have hq : Continuous (fun M : Mat r => L * MetricCompact.quadratic M v) :=
      continuous_const.mul (Complex.continuous_re.comp
        (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))
    have hlt : ∀ᶠ y in 𝓝 x, L * MetricCompact.quadratic (F y) v < b :=
      (hq.continuousAt.comp hf).eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨K,_,hk⟩ := MetricCompact.finite_integral_near (S := univ) (A := F)
      (fun j k => (continuousAt_pi.mp (continuousAt_pi.mp hf j) k).continuousWithinAt) hp b
    rw [nhdsWithin_univ] at hk
    refine ⟨K,?_⟩
    filter_upwards [hk,hlt] with y hy hy' e he hb
    exact hy _ (fun i => he.1 i j) (hb.trans hy'.le)
  choose K hK using hc
  have hinj : Function.Injective (fun e : RationalChange r => e.l.col) :=
    fun _ _ h => RationalChange.eq_of_left_eq (Matrix.ext fun i j => congrFun (congrFun h j) i)
  have hfin := (Set.Finite.pi' (fun j => (K j).finite_toSet)).preimage hinj.injOn
  refine ⟨hfin.toFinset,?_⟩
  filter_upwards [eventually_all.mpr hK] with y hy e he hq
  refine hfin.mem_toFinset.mpr fun j => hy j e he ?_
  simpa only [Matrix.mulVec_single_one] using hq (Pi.single j 1) (by simp)

theorem finite_changes_near (B : polarizedFrames w a Q) (L : ℝ) :
    ∃ K : Finset (RationalChange r), ∀ᶠ D in 𝓝 B, ∀ C : Mat r, Polarized w a Q C →
      (∀ p, step a D.val p = step a C p) → ∀ e : RationalChange r, e.integral →
        (∀ v, star v = v → sq w a Q C (e.l.mulVec v) ≤ L * sq w a Q C v) → e ∈ K := by
  obtain ⟨F,hc,hp,hf⟩ := exists_continuous_weilForm B.property
  obtain ⟨K,hK⟩ := finite_near hc hp L
  refine ⟨K,?_⟩
  filter_upwards [(continuous_subtype_val.tendsto B).eventually (hf.and hK)] with D h C hC he
  rw [h.1 C hC he] at h
  exact h.2

end ZilberPink.Coordinates.DiskMetric
