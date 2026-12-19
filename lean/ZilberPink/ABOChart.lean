import ZilberPink.ABODisk
import ZilberPink.AAQBoundary
import ZilberPink.ABMDepth
import ZilberPink.ABDScale

/-!
# Boundary charts and decay of arithmetic tests

In one affine target chart the omitted set pulls back to a
union of coordinate hyperplanes. The chart map need not be
injective or defined over the algebraic numbers.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Metric HalfplaneProduct MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} (M : ProjectiveModel X n)

/-- Analytic parametrization with coordinate divisors over the omitted set. -/
structure BoundaryChart where
  d : ℕ
  k : ℕ
  j : Fin n
  U : Set (Vec d)
  open_U : IsOpen U
  convex_U : Convex ℝ U
  K : Set (Vec d)
  compact_K : IsCompact K
  subset_U : K ⊆ U
  nonempty_K : K.Nonempty
  F : Vec d × Vec k → Vec n
  analytic : AnalyticOnNhd ℂ F (U ×ˢ ball 0 1)
  divisors : ∀ p ∈ U, ∀ w ∈ ball 0 1, F (p,w) ∈ M.affinePiece j (whole X) ↔ ∀ i, w i ≠ 0

namespace BoundaryChart

variable {M} (D : M.BoundaryChart)

instance : CompactSpace D.K := isCompact_iff_compactSpace.mp D.compact_K

def covered : Set X :=
  {y | M.rep y D.j ≠ 0 ∧ ∃ p ∈ D.K, ∃ w ∈ closedBall 0 (Real.exp (-1)), M.chart D.j y = D.F (p,w)}

theorem small_subset : closedBall (0 : Vec D.k) (Real.exp (-1)) ⊆ ball 0 1 :=
  closedBall_subset_ball (Real.exp_lt_one_iff.mpr (by norm_num))

theorem meets : ∃ y ∈ (whole X : Set X), M.rep y D.j ≠ 0 := by
  let z := fun _ : Fin D.k => Complex.I
  have hz : z ∈ upper D.k := fun _ => zero_lt_one
  obtain ⟨p,hp⟩ := D.nonempty_K
  obtain ⟨y,hy,hj,_⟩ := (D.divisors p (D.subset_U hp) _ (disk_mem hz)).mpr (disk_ne z)
  exact ⟨y,hy,hj⟩

theorem mem_locus {p : Vec D.d} (hp : p ∈ D.U) {w : Vec D.k} (hw : w ∈ ball 0 1) :
    D.F (p,w) ∈ PrimeChart.locus (M.chartPrime D.j (whole X) D.meets) := by
  intro q hq
  by_contra hn
  have ha : AnalyticAt ℂ (fun v => D.F (p,v)) w :=
    (D.analytic _ ⟨hp,hw⟩).comp (analyticAt_const.prod analyticAt_id)
  have hb : AnalyticAt ℂ (fun v => eval (D.F (p,v)) q) w :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp ha) q
  have hd := dense_pi (univ : Set (Fin D.k)) (fun _ _ => dense_compl_singleton (0:ℂ))
  obtain ⟨v,hv,hv',he⟩ := ((mem_closure_iff_frequently.mp (hd w)).and_eventually
    ((show ∀ᶠ v in 𝓝 w, v ∈ ball 0 1 from isOpen_ball.mem_nhds hw).and
      (hb.continuousAt.eventually_ne hn))).exists
  exact he (M.affinePiece_subset D.j (whole X) D.meets
    ((D.divisors p hp v hv').mpr (fun i => hv i (mem_univ i))) q hq)

private theorem lipschitz_tests (E : Finset (JetRing n)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ E, ∀ p ∈ D.K, ∀ v ∈ closedBall 0 (Real.exp (-1)),
      ∀ w ∈ closedBall 0 (Real.exp (-1)),
      dist (eval (D.F (p,v)) q) (eval (D.F (p,w)) q) ≤ L * dist v w := by
  classical
  let g := fun t (q : E) => eval (D.F t) q.val
  let T := D.K ×ˢ closedBall (0 : Vec D.k) (Real.exp (-1))
  have h : LocallyLipschitzOn T g := by
    intro t ht
    have ha : AnalyticAt ℂ g t := analyticAt_pi_iff.mpr fun q =>
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp
        (D.analytic t ⟨D.subset_U ht.1,D.small_subset ht.2⟩)) q.val
    obtain ⟨L,U,hU,hL⟩ := (ha.contDiffAt : ContDiffAt ℂ 1 g t).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩
  obtain ⟨L,hL⟩ := h.exists_lipschitzOnWith_of_compact (D.compact_K.prod (isCompact_closedBall _ _))
  refine ⟨L,L.coe_nonneg,fun q hq p hp v hv w hw => ?_⟩
  have he := hL.dist_le_mul (p,v) ⟨hp,hv⟩ (p,w) ⟨hp,hw⟩
  rw [dist_prod_same_left] at he
  exact (dist_le_pi_dist (g (p,v)) (g (p,w)) ⟨q,hq⟩).trans he

theorem sectorDecay (hM : M.StableOverAlgebraics) :
    ∃ (R : ℝ) (b : ℕ), 0 ≤ R ∧ ∀ u ≥ b, ∀ (p : D.K) (z : Vec D.k) (y : X),
      (∀ i, 1 ≤ (z i).im) → (∀ i, |(z i).re| ≤ Real.pi) →
      M.rep y D.j ≠ 0 → M.chart D.j y = D.F (p,disk z) → M.SectorDecay u R 1 y z := by
  obtain ⟨E,hE,he⟩ := hM.chart_boundary D.meets
  obtain ⟨b,hb⟩ := exists_finite_test_budget E hE
  obtain ⟨L,hL,hl⟩ := D.lipschitz_tests E
  let R := max Real.pi L
  refine ⟨R,b,hL.trans (le_max_right _ _),fun u hu p z y hz hr hj hy => ?_⟩
  have hv := disk_small hz
  have hy' : M.chart D.j y ∈ M.affinePiece D.j (whole X) := ⟨y,mem_univ _,hj,rfl⟩
  obtain ⟨q,hq,hn⟩ := (he _ (M.affinePiece_subset _ _ D.meets hy')).mp hy'
  intro i
  refine ⟨(hr i).trans (le_max_left _ _),D.j,hj,q,tests_mono _ hu (hb q hq),hn,?_⟩
  let w := Function.update (disk z) i 0
  obtain ⟨hw,hd⟩ := zero_coordinate i hv
  have hp := D.subset_U p.property
  have hq' : eval (D.F (p,w)) q = 0 := by
    by_contra hh
    have ht := (he _ (D.mem_locus hp (D.small_subset hw))).mpr ⟨q,hq,hh⟩
    exact (D.divisors _ hp w (D.small_subset hw)).mp ht i (Function.update_self _ _ _)
  have ht := hl q hq p p.property _ hv w hw
  rw [← hy,hq',dist_zero_right] at ht
  have hle : L ≤ Real.exp R :=
    (le_max_right _ _).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp R))
  rw [one_mul,sub_eq_add_neg,Real.exp_add,← norm_disk]
  exact ht.trans (mul_le_mul hle hd dist_nonneg (Real.exp_pos R).le)

end BoundaryChart
end
end ZilberPink.Coordinates.ProjectiveModel
