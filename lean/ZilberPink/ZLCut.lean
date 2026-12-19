import ZilberPink.ZLTests
import ZilberPink.ProjectiveDensity
import ZilberPink.ChartPrime

/-!
# Arithmetic components cut out on one standard affine chart
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

def chartCut (j : Fin n) (E : Finset (MvPolynomial (Fin n) ℂ)) : Set X :=
  {y | M.rep y j ≠ 0 → ∀ p ∈ E, eval (M.chart j y) p = 0}

theorem isClosed_chartCut (j : Fin n) (E : Finset (MvPolynomial (Fin n) ℂ)) :
    IsClosed (M.chartCut j E) := by
  have he : M.chartCut j E = ⋂ p ∈ E, {y | M.rep y j ≠ 0 → eval (M.chart j y) p = 0} := by
    ext y
    simp only [chartCut,mem_setOf_eq,mem_iInter]
    exact ⟨fun h p hp hj => h hj p hp,fun h hj p hp => h p hp hj⟩
  rw [he]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => M.isClosed_chart_equation j p

theorem chart_zero_homogeneous {j : Fin n} {y : X} {p : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hd : p.IsHomogeneous d) (hy : M.rep y j ≠ 0) : eval (M.chart j y) p = 0 ↔ eval (M.rep y) p = 0 := by
  have ht : M.chart j y = (M.rep y j)⁻¹ • M.rep y := funext fun i => div_eq_inv_mul _ _
  rw [ht,Chow.eval_smul_of_homogeneous hd,mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero hy))]

def chartBounded (k : ℕ) : Set (Subvariety X) :=
  {Z | ∃ (j : Fin n) (E : Finset (MvPolynomial (Fin n) ℂ)),
    (∃ y ∈ (Z : Set X), M.rep y j ≠ 0) ∧ (∀ p ∈ E, p ∈ tests (Fin n) k) ∧
      Z ∈ maximalMembers (inside (M.chartCut j E))}

theorem chartBounded_mono : Monotone M.chartBounded := by
  rintro i k hk Z ⟨j,E,hj,hE,hZ⟩
  exact ⟨j,E,hj,fun p hp => tests_mono _ hk (hE p hp),hZ⟩

theorem chartBounded_finite (k : ℕ) : (M.chartBounded k).Finite := by
  classical
  letI := M.noetherian
  let S := (tests_finite (Fin n) k).toFinset.powerset
  have hf : (⋃ j, ⋃ E ∈ S, maximalMembers (inside (M.chartCut j E))).Finite :=
    finite_iUnion fun j => S.finite_toSet.biUnion fun E _ => finite_maximalMembers_inside (M.isClosed_chartCut j E)
  refine hf.subset ?_
  rintro Z ⟨j,E,_,hE,hZ⟩
  refine mem_iUnion_of_mem j (mem_iUnion₂.mpr ⟨E,?_,hZ⟩)
  exact Finset.mem_powerset.mpr fun p hp => (tests_finite _ _).mem_toFinset.mpr (hE p hp)

theorem exists_chartBounded {Z : Subvariety X} (hZ : Chow.DefinedOverAlgebraics M.chow (Z : Set X)) :
    ∃ k, Z ∈ M.chartBounded k := by
  classical
  obtain ⟨x,hx⟩ := Z.isIrreducible.1
  obtain ⟨j,hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! he
    exact M.nonzero x (funext he)
  obtain ⟨E,hE,heq⟩ := hZ
  change Finset (MvPolynomial (Fin n) ℂ) at E
  have hv (y : X) (hy : M.rep y j ≠ 0) : y ∈ M.chartCut j E ↔ y ∈ (Z : Set X) := by
    have he (p) (hp : p ∈ E) : eval (M.chart j y) p = 0 ↔ eval (M.rep y) p = 0 := by
      obtain ⟨d,hd⟩ := (hE p hp).1
      exact M.chart_zero_homogeneous hd hy
    rw [heq]
    exact ⟨fun h => ⟨mem_univ _,fun p hp => (he p hp).mp (h hy p hp)⟩,
      fun h _ p hp => (he p hp).mpr (h.2 p hp)⟩
  choose k hk using fun p : E => (exists_test_iff p.val).mpr (hE _ p.property).2
  obtain ⟨b,hb⟩ := Finite.exists_le k
  refine ⟨b,j,E,⟨x,hx,hj⟩,fun p hp => tests_mono _ (hb ⟨p,hp⟩) (hk ⟨p,hp⟩),?_,?_⟩
  · exact fun y hy hyj => (hv y hyj).mpr hy hyj
  intro Y hY hlt
  let D := {y | M.rep y j = 0}
  have hD : IsClosed D := by simpa [D] using M.isClosed_chart_equation j 1
  have ht : (Y : Set X) ⊆ D ∪ (Z : Set X) := by
    intro y hy
    by_cases hyj : M.rep y j = 0
    · exact Or.inl hyj
    exact Or.inr ((hv y hyj).mp (hY hy))
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 D Z hD Z.isClosed ht with h | h
  · exact hj (h (hlt.le hx))
  exact hlt.not_ge h

variable {M}

theorem StableOverAlgebraics.defined_chartCut (h : M.StableOverAlgebraics) (j : Fin n)
    {E : Finset (MvPolynomial (Fin n) ℂ)} (hE : ∀ p ∈ E, ∀ e, IsAlgebraic ℚ (p.coeff e)) :
    Chow.DefinedOverAlgebraics M.chow (M.chartCut j E) := by
  apply (h.definedOverAlgebraics_iff_invariant (M.isClosed_chartCut j E)).mpr
  have ht (σ : ArithmeticAut) (x : X) (hx : x ∈ M.chartCut j E) : h.act σ x ∈ M.chartCut j E := by
    intro hj p hp
    have hj' := (h.chart_act σ.symm hj).1
    rw [h.act_symm,(h.act σ).symm_apply_apply] at hj'
    rw [(h.chart_act σ hj').2,eval_arithmetic σ _ (hE p hp),hx hj' p hp,map_zero]
  intro σ
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ht σ x hx
  intro x hx
  exact ⟨h.act σ.symm x,ht σ.symm x hx,by rw [h.act_symm,(h.act σ).apply_symm_apply]⟩

theorem StableOverAlgebraics.defined_of_chartBounded (h : M.StableOverAlgebraics)
    {Z : Subvariety X} {k : ℕ} (hz : Z ∈ M.chartBounded k) :
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  obtain ⟨j,E,_,he,hz⟩ := hz
  exact h.component_defined (M.isClosed_chartCut j E)
    (h.defined_chartCut j (fun p hp => (exists_test_iff p).mp ⟨k,he p hp⟩)) hz

end ZilberPink.Coordinates.ProjectiveModel
