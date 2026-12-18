import ZilberPink.AnalyticSystem

/-!
# Linear systems at points generic for polynomial relations

If every relation at the center persists locally, the minors of the
augmented matrix bound its rank nearby. A nonvanishing minor of the
original matrix gives the opposite bound. Equality of the two ranks
gives consistency. The argument requires no common neighborhood for
the infinitely many relations.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {R I J : Type*} [CommRing R] [Fintype I] [Fintype J] {s : ℕ}

/-- For a matrix obtained by specialization of a coefficient ring, it
suffices that each element vanishing at the center vanish eventually. -/
theorem eventually_rank_le_of_relations {α : Type*} {l : Filter α}
    {φ : α → R →+* ℂ} {t : α} (A : Matrix I J R)
    (hgen : ∀ p : R, φ t p = 0 → ∀ᶠ z in l, φ z p = 0) :
    ∀ᶠ z in l, (A.map (φ z)).rank ≤ (A.map (φ t)).rank := by
  let M := fun z => A.map (φ z)
  let k := (M t).rank + 1
  have hz (row : Fin k → I) (col : Fin k → J) :
      ∀ᶠ z in l, ((M z).submatrix row col).det = 0 := by
    have he (z : α) : φ z (A.submatrix row col).det = ((M z).submatrix row col).det :=
      (φ z).map_det (A.submatrix row col)
    have h₀ : φ t (A.submatrix row col).det = 0 := by
      rw [he]
      by_contra h
      have hle := (M t).rank_submatrix_le row col
      have hf : ((M t).submatrix row col).rank = k := by
        simpa using (Matrix.linearIndependent_rows_of_det_ne_zero h).rank_matrix
      rw [hf] at hle
      exact Nat.not_succ_le_self _ hle
    exact (hgen _ h₀).mono fun z h => (he z).symm.trans h
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hz i)] with z h
  change (M z).rank ≤ (M t).rank
  by_contra hn
  let p := (Fintype.equivFin I).symm
  let q := (Fintype.equivFin J).symm
  have hle : k ≤ ((M z).submatrix p q).rank := by
    rw [(M z).rank_submatrix p q]
    exact Nat.succ_le_of_lt (lt_of_not_ge hn)
  obtain ⟨i, j, hd⟩ := (FlagRank.rank_iff_minor _ _).mp hle
  exact hd (h (p ∘ i) (q ∘ j))

private def augment {K : Type*} (A : Matrix I J K) (b : I → K) :
    Matrix I (Option J) K := fun i j => j.elim (b i) (A i)

omit [Fintype I] [Fintype J] in
private theorem map_augment (A : Matrix I J R) (b : I → R) (φ : R →+* ℂ) :
    (augment A b).map φ = augment (A.map φ) (φ ∘ b) := by
  ext i j
  cases j <;> rfl

omit [Fintype I] in
private theorem range_augment (A : Matrix I J ℂ) (b : I → ℂ) :
    (augment A b).mulVecLin.range = A.mulVecLin.range ⊔ Submodule.span ℂ {b} := by
  have he : Set.range (augment A b).col = Set.range A.col ∪ {b} := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      cases j with
      | none => exact Or.inr rfl
      | some j => exact Or.inl ⟨j, rfl⟩
    · rintro (⟨j, rfl⟩ | rfl)
      · exact ⟨some j, rfl⟩
      · exact ⟨none, rfl⟩
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, he, Submodule.span_union]

omit [Fintype I] in
private theorem rank_augment_iff (A : Matrix I J ℂ) (b : I → ℂ) :
    (augment A b).rank = A.rank ↔ ∃ v, A.mulVec v = b := by
  have hl : A.mulVecLin.range ≤ (augment A b).mulVecLin.range := by
    rw [range_augment]
    exact le_sup_left
  constructor
  · intro h
    have he := Submodule.eq_of_le_of_finrank_eq hl h.symm
    change b ∈ A.mulVecLin.range
    rw [he, range_augment]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton b))
  · intro h
    have hh : Submodule.span ℂ {b} ≤ A.mulVecLin.range :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)
    have he : (augment A b).mulVecLin.range = A.mulVecLin.range := by
      rw [range_augment, sup_eq_left.mpr hh]
    exact congrArg (fun S : Submodule ℂ (I → ℂ) => Module.finrank ℂ S) he

/-- The augmented and original matrices have equal, locally constant
rank when the equations at the center are consistent and relations
in the coefficient ring persist locally. -/
theorem eventually_consistent_of_relations {φ : Vec s → R →+* ℂ}
    (A : Matrix I J R) (b : I → R)
    (ha : ∀ i j, AnalyticAt ℂ (fun z => φ z (A i j)) 0)
    (hgen : ∀ p : R, φ 0 p = 0 → ∀ᶠ z in 𝓝 (0 : Vec s), φ z p = 0)
    (h₀ : ∃ v, (A.map (φ 0)).mulVec v = φ 0 ∘ b) :
    ∀ᶠ z in 𝓝 (0 : Vec s), (A.map (φ z)).rank = (A.map (φ 0)).rank ∧
      ∃ v, (A.map (φ z)).mulVec v = φ z ∘ b := by
  let M := fun z => A.map (φ z)
  have ht := (rank_augment_iff (M 0) _).mpr h₀
  have hlo := eventually_rank_ge_center (M := M) ha
  have hhi := eventually_rank_le_of_relations (augment A b) hgen
  filter_upwards [hlo, hhi] with z hl hh
  rw [map_augment, map_augment, ht] at hh
  have hm : (M z).rank ≤ (augment (M z) (φ z ∘ b)).rank :=
    (augment (M z) (φ z ∘ b)).rank_submatrix_le id some
  exact ⟨le_antisymm (hm.trans hh) hl,
    (rank_augment_iff (M z) _).mp (le_antisymm (hh.trans hl) hm)⟩

variable {M : Vec s → Matrix I J ℂ}

/-- Apply persistence to rational polynomials in the entries of the
matrix. A rational right-hand side needs no additional parameters. -/
theorem eventually_consistent_of_rational_relations
    (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) 0) (b : I → ℚ)
    (hgen : ∀ p : MvPolynomial (I × J) ℚ,
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => M 0 ij.1 ij.2) p = 0 →
      ∀ᶠ z in 𝓝 (0 : Vec s),
        MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => M z ij.1 ij.2) p = 0)
    (h₀ : ∃ v, (M 0).mulVec v = fun i => (b i : ℂ)) :
    ∀ᶠ z in 𝓝 (0 : Vec s), (M z).rank = (M 0).rank ∧
      ∃ v, (M z).mulVec v = fun i => (b i : ℂ) := by
  let φ := fun z => MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij : I × J => M z ij.1 ij.2)
  let A : Matrix I J (MvPolynomial (I × J) ℚ) := fun i j => MvPolynomial.X (i, j)
  let B : I → MvPolynomial (I × J) ℚ := fun i => MvPolynomial.C (b i)
  have he (z : Vec s) : A.map (φ z) = M z := by
    ext i j
    exact MvPolynomial.eval₂_X _ _ _
  have hb (z : Vec s) : φ z ∘ B = fun i => (b i : ℂ) := by
    funext i
    exact MvPolynomial.eval₂_C _ _ _
  have ha (i : I) (j : J) : AnalyticAt ℂ (fun z => φ z (A i j)) 0 := by
    change AnalyticAt ℂ (fun z => A.map (φ z) i j) 0
    simp only [he]
    exact hM i j
  have h₀' : ∃ v, (A.map (φ 0)).mulVec v = φ 0 ∘ B := by
    rw [he, hb]
    exact h₀
  simpa only [he, hb] using eventually_consistent_of_relations A B ha hgen h₀'

/-- A rational vector in the image at a point generic for rational
relations admits a local analytic lift. -/
theorem exists_analytic_solution_of_rational_relations
    (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) 0) (b : I → ℚ)
    (hgen : ∀ p : MvPolynomial (I × J) ℚ,
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => M 0 ij.1 ij.2) p = 0 →
      ∀ᶠ z in 𝓝 (0 : Vec s),
        MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => M z ij.1 ij.2) p = 0)
    (h₀ : ∃ v, (M 0).mulVec v = fun i => (b i : ℂ)) :
    ∃ u : Vec s → J → ℂ, AnalyticAt ℂ u 0 ∧
      ∀ᶠ z in 𝓝 (0 : Vec s), (M z).mulVec (u z) = fun i => (b i : ℂ) :=
  exists_analytic_solution hM
    ((eventually_consistent_of_rational_relations hM b hgen h₀).mono fun _ h => ⟨h.1.le, h.2⟩)

end ZilberPink.Coordinates
