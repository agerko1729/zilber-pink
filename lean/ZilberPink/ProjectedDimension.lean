import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import ZilberPink.ProjectiveTopology

/-!
# A lower bound on algebraic dimension from a holomorphic immersion

Project the chart along a linear left inverse of the derivative. The
inverse function theorem gives a neighborhood in the projected image.
At each step, slicing at a level outside a finite exceptional set cuts
every relevant irreducible component properly. This produces a chain of
irreducible closed sets of the required length.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter TopologicalSpace
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {n k : ℕ} (M : ProjectiveModel X n)

/-- The zero locus of a linear form in homogeneous coordinates is closed. -/
theorem isClosed_rep_ker (L : Vec n →ₗ[ℂ] ℂ) : IsClosed {x | L (M.rep x) = 0} := by
  classical
  let b := Pi.basisFun ℂ (Fin n)
  let p : MvPolynomial (Fin n) ℂ :=
    ∑ i, MvPolynomial.X i * MvPolynomial.C (L (b i))
  have hp (v : Vec n) : MvPolynomial.eval v p = L v := by
    have h := congrArg L (b.sum_repr v)
    simpa only [map_sum, map_smul, smul_eq_mul, b, Pi.basisFun_repr, p, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C] using h
  apply (M.closed_iff _).mpr
  refine ⟨{v | L v = 0}, ⟨⟨{p}, ?_⟩, ?_⟩, rfl⟩
  · ext v
    simp [hp]
  · intro v hv a _
    change L v = 0 at hv
    change L (a • v) = 0
    rw [map_smul, hv, smul_zero]

/-- Clear the chart denominator to extend a coordinate level to a closed set. -/
theorem exists_closed_level (j : Fin n) (L : Vec n →ₗ[ℂ] ℂ) (a : ℂ) :
    ∃ H : Set X, IsClosed H ∧ ∀ x, M.rep x j ≠ 0 → (x ∈ H ↔ L (M.chart j x) = a) := by
  let T : Vec n →ₗ[ℂ] ℂ := L - a • LinearMap.proj j
  refine ⟨_, M.isClosed_rep_ker T, fun x hx => ?_⟩
  have he : M.chart j x = (M.rep x j)⁻¹ • M.rep x := by
    ext i
    simp [chart, div_eq_mul_inv, mul_comm]
  change L (M.rep x) - a * M.rep x j = 0 ↔ _
  rw [he, map_smul, smul_eq_mul, inv_mul_eq_div, div_eq_iff hx, sub_eq_zero]

/-- Infinitely many parallel slices of a neighborhood are neighborhoods
of the remaining coordinates. -/
private theorem slice_neighborhood {v : Vec (k + 1)} {U : Set (Vec (k + 1))}
    (hU : U ∈ 𝓝 v) {S : Set ℂ} (hS : S.Finite) :
    ∃ a ∉ S, ∀ᶠ w in 𝓝 (Fin.tail v), Fin.cons a w ∈ U := by
  obtain ⟨B, hBU, ho, hv⟩ := mem_nhds_iff.mp hU
  have hc : Continuous (fun a : ℂ => (Fin.cons a (Fin.tail v) : Vec (k + 1))) :=
    Continuous.finCons (A := fun _ : Fin (k + 1) => ℂ) continuous_id continuous_const
  have hm : {a : ℂ | Fin.cons a (Fin.tail v) ∈ B} ∈ 𝓝 (v 0) :=
    (ho.preimage hc).mem_nhds (by simpa using hv)
  obtain ⟨a, ha, hn⟩ := (infinite_of_mem_nhds (v 0) hm).exists_notMem_finite hS
  have hc' : Continuous (fun w : Vec k => (Fin.cons a w : Vec (k + 1))) :=
    Continuous.finCons (A := fun _ : Fin (k + 1) => ℂ) continuous_const continuous_id
  exact ⟨a, hn, Filter.mem_of_superset ((ho.preimage hc').mem_nhds ha) (fun _ h => hBU h)⟩

/-- If a projection covers a neighborhood and its coordinate levels extend
to closed sets, the source contains a sufficiently large subvariety meeting
the domain of the projection. -/
theorem exists_subvariety_of_projection [NoetherianSpace X] [T1Space X] [IrreducibleSpace X]
    (hfin : Order.height (whole X) < ⊤) {D A : Set X} (hA : IsClosed A)
    (G : X → Vec k)
    (hc : ∀ i a, ∃ H : Set X, IsClosed H ∧ ∀ x ∈ D, x ∈ H ↔ G x i = a)
    {v : Vec k} (hv : G '' (A ∩ D) ∈ 𝓝 v) :
    ∃ Z : Subvariety X, (Z : Set X) ⊆ A ∧ ((Z : Set X) ∩ D).Nonempty ∧ (k : ℤ) ≤ sdim Z := by
  classical
  induction k generalizing A with
  | zero =>
    obtain ⟨x, ⟨hx, hd⟩, _⟩ := mem_of_mem_nhds hv
    exact ⟨⟨{x}, isIrreducible_singleton, isClosed_singleton⟩, singleton_subset_iff.mpr hx,
      ⟨x, mem_singleton x, hd⟩, Int.natCast_nonneg _⟩
  | succ k ih =>
    obtain ⟨S, hS, hcl, hir, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hA
    let level (T : Set X) := if h : (T ∩ D).Nonempty then G h.choose 0 else 0
    obtain ⟨a, ha, hw⟩ := slice_neighborhood hv (hS.image level)
    obtain ⟨H, hH, heH⟩ := hc 0 a
    let F (x : X) := Fin.tail (G x)
    have hu : F '' ((A ∩ H) ∩ D) ∈ 𝓝 (Fin.tail v) := by
      filter_upwards [hw] with w h
      obtain ⟨x, ⟨hx, hd⟩, heq⟩ := h
      refine ⟨x, ⟨⟨hx, (heH x hd).mpr ?_⟩, hd⟩, ?_⟩
      · rw [heq, Fin.cons_zero]
      · simp [F, heq]
    obtain ⟨Z, hz, hd, hk⟩ := ih (hA.inter hH) F (fun i => hc i.succ) hu
    have hsub : (Z : Set X) ⊆ ⋃₀ (hS.toFinset : Set (Set X)) := by
      rw [hS.coe_toFinset, ← he]
      exact hz.trans inter_subset_left
    obtain ⟨T, ht, hzt⟩ := isIrreducible_iff_sUnion_isClosed.mp Z.isIrreducible hS.toFinset
      (fun T h => hcl T (hS.mem_toFinset.mp h)) hsub
    have htS := hS.mem_toFinset.mp ht
    have hdT : (T ∩ D).Nonempty := hd.mono (inter_subset_inter_left D hzt)
    let Y : Subvariety X := ⟨T, hir T htS, hcl T htS⟩
    have hlt : Z < Y := by
      refine lt_iff_le_not_ge.mpr ⟨hzt, fun h => ha ⟨T, htS, ?_⟩⟩
      simp only [level, dif_pos hdT]
      exact (heH _ hdT.choose_spec.2).mp (hz (h hdT.choose_spec.1)).2
    have := sdim_strictMono hfin hlt
    exact ⟨Y, he.symm ▸ subset_sUnion_of_mem htS, hdT, by omega⟩

/-- A closed locus containing an immersed germ has an irreducible
subvariety of dimension at least that of the germ. -/
theorem exists_subvariety_of_immersion [IrreducibleSpace X] (hfin : Order.height (whole X) < ⊤)
    {A : Set X} (hA : IsClosed A) {center : Vec k} {f : Vec k → X} {j : Fin n}
    (hz : ∀ᶠ t in 𝓝 center, f t ∈ A) (hj : ∀ᶠ t in 𝓝 center, M.rep (f t) j ≠ 0)
    (ha : AnalyticAt ℂ (M.chart j ∘ f) center)
    (hi : Function.Injective (fderiv ℂ (M.chart j ∘ f) center)) :
    ∃ Z : Subvariety X, (Z : Set X) ⊆ A ∧ (k : ℤ) ≤ sdim Z := by
  letI := M.noetherian
  letI := M.t1
  let L := fderiv ℂ (M.chart j ∘ f) center
  let P := LinearMap.toContinuousLinearMap L.toLinearMap.leftInverse
  have hs : (P.comp L).range = ⊤ := LinearMap.range_eq_top.mpr fun w =>
    ⟨w, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi) w⟩
  let G := P ∘ M.chart j
  let D := {x | M.rep x j ≠ 0}
  have hd : HasStrictFDerivAt (G ∘ f) (P.comp L) center :=
    P.hasStrictFDerivAt.comp center ha.hasStrictFDerivAt
  have hv : G '' (A ∩ D) ∈ 𝓝 ((G ∘ f) center) := by
    rw [← hd.map_nhds_eq_of_surj hs, Filter.mem_map]
    filter_upwards [hz, hj] with t ht h'
    exact ⟨f t, ⟨ht, h'⟩, rfl⟩
  have hc (i : Fin k) (a : ℂ) :
      ∃ H : Set X, IsClosed H ∧ ∀ x ∈ D, x ∈ H ↔ G x i = a :=
    M.exists_closed_level j ((LinearMap.proj i).comp P.toLinearMap) a
  obtain ⟨Y, hy, _, hk⟩ := exists_subvariety_of_projection hfin hA G hc hv
  exact ⟨Y, hy, hk⟩

/-- An injective chart derivative on a holomorphic plot of dimension
`k` forces every subvariety containing the germ to have dimension at
least `k`. -/
theorem immersion_dim_le [IrreducibleSpace X] (hfin : Order.height (whole X) < ⊤)
    {Z : Subvariety X} {f : Vec k → X} {j : Fin n}
    (hz : ∀ᶠ t in 𝓝 0, f t ∈ Z) (hj : ∀ᶠ t in 𝓝 0, M.rep (f t) j ≠ 0)
    (ha : AnalyticAt ℂ (M.chart j ∘ f) 0)
    (hi : Function.Injective (fderiv ℂ (M.chart j ∘ f) 0)) : (k : ℤ) ≤ sdim Z := by
  obtain ⟨Y, hy, hk⟩ := M.exists_subvariety_of_immersion hfin Z.isClosed hz hj ha hi
  exact hk.trans ((sdim_strictMono hfin).monotone hy)

end ZilberPink.Coordinates.ProjectiveModel
