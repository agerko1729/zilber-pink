import ZilberPink.BBTExistDivision
import ZilberPink.AlgebraicLocalSmooth
import ZilberPink.ADCRational

/-!
# Local regularity of rational holomorphic functions
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial ComplexGerms
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {j : Fin n} {f : X → ℂ} {a b p : PrimeChart.Pol n}

private theorem eq_on_chart (hf : ∀ x, M.GermAnalytic f x)
    (hp : ∃ x, M.rep x j ≠ 0 ∧ eval (M.chart j x) p ≠ 0)
    (he : ∀ x, M.rep x j ≠ 0 → eval (M.chart j x) p ≠ 0 → eval (M.chart j x) a = eval (M.chart j x) b * f x)
    {x : X} (hx : M.rep x j ≠ 0) : eval (M.chart j x) a = eval (M.chart j x) b * f x := by
  let C := {x | M.rep x j ≠ 0 → eval (M.chart j x) p = 0}
  have hn : ¬ (whole X : Set X) ⊆ C := by
    obtain ⟨y,hy,h⟩ := hp
    exact fun hs => h (hs (mem_univ y) hy)
  have hfreq : M.point x ∈ closure (M.value ⁻¹' ((whole X : Set X) \ C)) := by
    rw [M.closure_diff (M.isClosed_chart_equation j p) hn]
    exact mem_univ _
  have ha (u : PrimeChart.Pol n) : ContinuousAt (fun y => eval (M.chart j (M.value y)) u) (M.point x) :=
    u.continuous_eval.continuousAt.comp (germAnalytic_chart hx).continuousAt
  by_contra h
  have ht := ((ha a).sub ((ha b).mul (hf x).continuousAt)).eventually_ne (sub_ne_zero.mpr h)
  obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hfreq).and_eventually ht).exists
  have h₁ : M.rep (M.value y) j ≠ 0 := fun h => hy.2 (fun hn => (hn h).elim)
  have h₂ : eval (M.chart j (M.value y)) p ≠ 0 := fun h => hy.2 (fun _ => h)
  exact hy' (sub_eq_zero.mpr (he _ h₁ h₂))

theorem ratio_of_analytic_graph (hs : M.Smooth) (hf : ∀ x, M.GermAnalytic f x)
    (hg : IsClosed (M.scalarGraph f)) (x : X) :
    ∃ (j : Fin n) (a b : PrimeChart.Pol n),
      M.rep x j ≠ 0 ∧ eval (M.chart j x) b ≠ 0 ∧
        ∀ y, M.rep y j ≠ 0 → eval (M.chart j y) a = eval (M.chart j y) b * f y := by
  obtain ⟨j,hj,F,hF,he⟩ := hf x
  let Y := whole X
  have hx : x ∈ (Y : Set X) := mem_univ _
  have he' : ∃ y ∈ (Y : Set X), M.rep y j ≠ 0 := ⟨x,hx,hj⟩
  let P := M.chartPrime j Y he'
  obtain ⟨a,b,⟨z,_,hz,hzb⟩,hab⟩ := rational_of_closed_graph hg he'
  have hb : ∃ y, M.rep y j ≠ 0 ∧ eval (M.chart j y) b ≠ 0 := ⟨z,hz,hzb⟩
  have hh (y : X) (hy : M.rep y j ≠ 0) : eval (M.chart j y) a = eval (M.chart j y) b * f y := by
    refine eq_on_chart hf hb ?_ hy
    intro w hw hw'
    rw [hab w (mem_univ w) hw hw',mul_div_cancel₀ _ hw']
  have hp := M.affinePiece_subset j Y he'
  have hv : M.chart j x ∈ PrimeChart.locus P := hp ⟨x,hx,hj,rfl⟩
  have hnear := M.eventually_affinePiece j Y he' hj
  have ho : BiholomorphicAt (M.affinePiece j Y) (M.chart j x) (PrimeChart.locus P) (M.chart j x) :=
    ⟨id,id,analyticAt_id,analyticAt_id,rfl,rfl,.of_forall fun _ h => ⟨hp h,rfl⟩,
      hnear.mono fun _ he h => ⟨he h,rfl⟩⟩
  have hr := ho.regularAt (M.regularAt_of_regularLocalRing Y hx hj ((M.smooth_iff_regularLocalRing.mp hs) x j hj))
  have ht : ∀ᶠ v in 𝓝 (M.chart j x), v ∈ PrimeChart.locus P → eval v a = eval v b * F v := by
    obtain ⟨U,hU,hu⟩ := he.in_chart hj
    filter_upwards [hnear,hU] with v hv' hv'' hv
    obtain ⟨y,_,hy,rfl⟩ := hv' hv
    rw [hh y hy,hu y hy hv'']
  let A := PrimeChart.Coord P
  let I := PrimeChart.pointIdeal P hv
  let R := PrimeChart.Local P hv
  let φ := algebraMap A R
  let c := PrimeChart.coordMap P
  have hd : φ (c a) ∈ (Ideal.span {c b}).map φ := by
    rw [Ideal.map_span,image_singleton,Ideal.mem_span_singleton]
    exact PrimeChart.local_dvd_of_analytic hv hr hF ht
  obtain ⟨s,hts,hc⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl R _ _).mp hd
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hc
  refine ⟨j,PrimeChart.liftCoord P t,PrimeChart.liftCoord P s,hj,?_,fun y hy => eq_on_chart hf hb ?_ hy⟩
  · rw [← PrimeChart.character_coordMap P hv,PrimeChart.coordMap_liftCoord]
    exact hts
  intro v hv hne
  have hm : M.chart j v ∈ PrimeChart.locus P := hp ⟨v,mem_univ _,hv,rfl⟩
  have he := congrArg (PrimeChart.character P hm) ht
  simp only [c,map_mul,PrimeChart.character_coordMap,hh v hv] at he
  rw [← PrimeChart.character_coordMap P hm,PrimeChart.coordMap_liftCoord,
    ← PrimeChart.character_coordMap P hm,PrimeChart.coordMap_liftCoord]
  apply mul_left_cancel₀ hne
  rw [← he,mul_left_comm]

end
end ZilberPink.Coordinates.ProjectiveModel
