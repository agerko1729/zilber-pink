import ZilberPink.SPModel
import ZilberPink.SPRegular

/-! # Regular projections and pairings for Segre products -/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Segre

variable {X T U : Type} [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace U] {n m d : ℕ}
    (M : ProjectiveModel X n) (N : ProjectiveModel T m) {P : ProjectiveModel U d}
    {i : Fin n} {j : Fin m} {u : M.Product N}

theorem segre_chart_col (hj : N.rep u.snd j ≠ 0) :
    col j ((M.segre N).chart (index i j) u) = M.chart i u.fst := by
  rw [segre_chart, col_tensor, chart, div_self hj, one_smul]

theorem segre_chart_row (hi : M.rep u.fst i ≠ 0) :
    row i ((M.segre N).chart (index i j) u) = N.chart j u.snd := by
  rw [segre_chart, row_tensor, chart, div_self hi, one_smul]

theorem segre_nonzero_iff :
    (M.segre N).rep u (index i j) ≠ 0 ↔ M.rep u.fst i ≠ 0 ∧ N.rep u.snd j ≠ 0 := by
  rw [segre_rep_index, mul_ne_zero_iff]

theorem regular_fst : (M.segre N).RegularInCharts M Product.fst := by
  intro u
  obtain ⟨i, hi⟩ := exists_nonzero (M.nonzero u.fst)
  obtain ⟨j, hj⟩ := exists_nonzero (N.nonzero u.snd)
  refine ⟨_, index i j, i, fun k => MvPolynomial.X (index k j), fun _ => 1, (M.segre N).isOpen_chartDomain (index i j),
    (M.segre_nonzero_iff N).mpr ⟨hi, hj⟩, fun y hy => ?_⟩
  obtain ⟨hi, hj⟩ := (M.segre_nonzero_iff N).mp hy
  refine ⟨hy, hi, fun k => ⟨by simp, ?_⟩⟩
  rw [MvPolynomial.eval_X, map_one, div_one]
  exact (congrFun (M.segre_chart_col N hj) k).symm

theorem regular_snd : (M.segre N).RegularInCharts N Product.snd := by
  intro u
  obtain ⟨i, hi⟩ := exists_nonzero (M.nonzero u.fst)
  obtain ⟨j, hj⟩ := exists_nonzero (N.nonzero u.snd)
  refine ⟨_, index i j, j, fun k => MvPolynomial.X (index i k), fun _ => 1, (M.segre N).isOpen_chartDomain (index i j),
    (M.segre_nonzero_iff N).mpr ⟨hi, hj⟩, fun y hy => ?_⟩
  obtain ⟨hi, hj⟩ := (M.segre_nonzero_iff N).mp hy
  refine ⟨hy, hj, fun k => ⟨by simp, ?_⟩⟩
  rw [MvPolynomial.eval_X, map_one, div_one]
  exact (congrFun (M.segre_chart_row N hi) k).symm

theorem RegularInCharts.segreMk {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    {f : U → X} {g : U → T} (hf : P.RegularInCharts M f) (hg : P.RegularInCharts N g) :
    P.RegularInCharts (M.segre N) (fun u => Product.mk (f u) (g u)) := by
  intro u
  obtain ⟨A, i, j, F, D, ho, hu, ha⟩ := hf u
  obtain ⟨B, k, G, E, hp, hv, hb⟩ := hg.source_chart (ha u hu).1
  let num := fun t : Fin (n*m) => F (finProdFinEquiv.symm t).1 * G (finProdFinEquiv.symm t).2
  let den := fun t : Fin (n*m) => D (finProdFinEquiv.symm t).1 * E (finProdFinEquiv.symm t).2
  refine ⟨A ∩ B, i, index j k, num, den, ho.inter hp, ⟨hu, hv⟩, fun y hy => ?_⟩
  obtain ⟨hi, hj, hf'⟩ := ha y hy.1
  obtain ⟨_, hk, hg'⟩ := hb y hy.2
  refine ⟨hi, (M.segre_nonzero_iff N).mpr ⟨hj, hk⟩, fun l => ?_⟩
  rw [segre_chart]
  obtain ⟨⟨t, v⟩, rfl⟩ := finProdFinEquiv.surjective l
  simp only [num, den, tensor, Equiv.symm_apply_apply, map_mul]
  exact ⟨mul_ne_zero (hf' t).1 (hg' v).1, by rw [(hf' t).2, (hg' v).2, div_mul_div_comm]⟩

theorem regular_mk_left (x : X) : N.RegularInCharts (M.segre N) (fun y => Product.mk x y) :=
  (N.regular_const M x).segreMk N.regular_id

theorem regular_mk_right (y : T) : M.RegularInCharts (M.segre N) (fun x => Product.mk x y) :=
  M.regular_id.segreMk (M.regular_const N y)

end ZilberPink.Coordinates.ProjectiveModel
