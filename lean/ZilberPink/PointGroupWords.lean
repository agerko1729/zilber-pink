import ZilberPink.BoundedMatrixWord
import ZilberPink.MatrixProductGroup
import ZilberPink.SplitTorus
import ZilberPink.TensorConjugates

/-!
# A bounded product defining the point group in GL

The complex split torus in each conjugate splitting frame has
prime vanishing ideal. Products of these tori are invariant
as a family under field automorphisms. Their closure in GL is
rational and minimal among rational groups containing the
Hodge torus. A single word of length at most the square of
the rank is dense in this group.
-/

namespace ZilberPink.Coordinates.MatrixWords

open Filter Set
open scoped Topology

variable {r : ℕ} (w : ℤ) (a : Fin r → ℤ) {B : Mat r}

theorem one_mem_split (hB : B.det ≠ 0) : 1 ∈ splitTorus w a B := by
  apply hodgeTorus_le_splitTorus w a B hB
  exact ⟨1, one_ne_zero, by simp⟩

theorem prime_split (B : Mat r) : (vanishing (splitTorus w a B)).IsPrime := by
  let F := fun t : ℂ × ℂ => splitOperator w a B (Complex.exp t.1) (Complex.exp t.2)
  have hF (t) : F t ∈ splitTorus w a B := ⟨_, _, Complex.exp_ne_zero _, Complex.exp_ne_zero _, rfl⟩
  have hr : splitTorus w a B ⊆ range F := by
    rintro _ ⟨u, v, hu, hv, rfl⟩
    exact ⟨(Complex.log u, Complex.log v), by simp only [F, Complex.exp_log hu, Complex.exp_log hv]⟩
  have ha (p : Pol r) : AnalyticOnNhd ℂ (fun t => eval (F t) p) univ := by
    let entries := fun t (ij : Fin r × Fin r) => F t ij.1 ij.2
    have he (ij : Fin r × Fin r) : AnalyticOnNhd ℂ (fun t => entries t ij) univ :=
      fun t _ => splitOperator_exp_analyticAt w a B analyticAt_fst analyticAt_snd _ _
    exact AnalyticOnNhd.aeval_mvPolynomial (f := entries) he p
  refine ⟨vanishing_ne_top ⟨_, hF 0⟩, fun {p q} hpq => ?_⟩
  by_cases hp : p ∈ vanishing (splitTorus w a B)
  · exact .inl hp
  rw [mem_vanishing] at hp
  push Not at hp
  obtain ⟨T, hT, hn⟩ := hp
  obtain ⟨x, rfl⟩ := hr hT
  have hz : ∀ᶠ t in 𝓝 x, eval (F t) q = 0 := by
    filter_upwards [((ha p) x (mem_univ x)).continuousAt.eventually_ne hn] with t ht
    have he := (mem_vanishing _).mp hpq _ (hF t)
    rw [map_mul, mul_eq_zero] at he
    exact he.resolve_left ht
  refine .inr ((mem_vanishing _).mpr fun A hA => ?_)
  obtain ⟨t, rfl⟩ := hr hA
  exact (ha q).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x) hz (mem_univ t)

theorem splitOperator_map (hB : B.det ≠ 0) (σ : ℂ ≃+* ℂ) (u v : ℂ) :
    (splitOperator w a B u v).map σ = splitOperator w a (B.map σ) (σ u) (σ v) := by
  have hi : (B⁻¹).map σ = (B.map σ)⁻¹ := by
    have h : B.map σ * (B⁻¹).map σ = 1 := by
      rw [← Matrix.map_mul, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB), Matrix.map_one _ σ.map_zero σ.map_one]
    calc
      _ = (B.map σ)⁻¹ * (B.map σ * (B⁻¹).map σ) := by
        rw [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_map_aut σ hB)), one_mul]
      _ = _ := by rw [h, mul_one]
  have hd : (Matrix.diagonal (fun i => u ^ a i * v ^ (w - a i))).map σ =
      Matrix.diagonal (fun i => σ u ^ a i * σ v ^ (w - a i)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.map_apply, Matrix.diagonal_apply_eq, map_mul, map_zpow₀]
    · simp only [Matrix.map_apply, Matrix.diagonal_apply_ne _ h, map_zero]
  simp only [splitOperator, Matrix.map_mul, hi, hd]

def conjugates (B : Mat r) (σ : ℂ ≃+* ℂ) : Set (Mat r) := splitTorus w a (B.map σ)

theorem conjugates_le (hB : B.det ≠ 0) (σ : ℂ ≃+* ℂ) :
    conjugates w a B σ ⊆ pointGroup w a B := by
  rintro _ ⟨u, v, hu, hv, rfl⟩
  have he := (rational_pointGroup w a B hB).map_mem σ
    (splitTorus_le_pointGroup w a B hB
      (show splitOperator w a B (σ.symm u) (σ.symm v) ∈ splitTorus w a B from
        ⟨_, _, by simpa using hu, by simpa using hv, rfl⟩))
  rwa [splitOperator_map w a hB, σ.apply_symm_apply, σ.apply_symm_apply] at he

theorem products_map_aut (hB : B.det ≠ 0) (σ : ℂ ≃+* ℂ) :
    ∀ T ∈ products (conjugates w a B), T.map σ ∈ products (conjugates w a B) := by
  change products (conjugates w a B) ⊆ {T : Mat r | T.map σ ∈ products (conjugates w a B)}
  apply iUnion_subset
  intro l
  induction l with
  | nil =>
    refine singleton_subset_iff.mpr ?_
    change (1 : Mat r).map σ ∈ products _
    rw [Matrix.map_one _ σ.map_zero σ.map_one]
    exact one_mem_products _
  | cons e l ih =>
    rintro _ ⟨_, ⟨u, v, hu, hv, rfl⟩, T, hT, rfl⟩
    change (splitOperator w a (B.map e) u v * T).map σ ∈ products _
    rw [Matrix.map_mul, splitOperator_map w a (det_map_aut e hB)]
    refine products_mul (subset_products _ (e.trans σ) ?_) (ih hT)
    exact ⟨σ u, σ v, by simpa using hu, by simpa using hv, rfl⟩

theorem pointGroup_eq_groupClosure (hB : B.det ≠ 0) :
    pointGroup w a B = groupClosure (conjugates w a B) := by
  refine Subset.antisymm (pointGroup_le _ _ _ (rational_groupClosure (products_map_aut w a hB)) ?_)
    (groupClosure_le (rational_pointGroup w a B hB) (conjugates_le w a hB))
  intro T hT
  exact ⟨torus_invertible w a B hB hT,
    subset_affine _ (subset_products _ (RingEquiv.refl ℂ) (hodgeTorus_le_splitTorus w a B hB hT))⟩

/-- The point group is the invertible part of the complex affine
Zariski closure of one product of at most `r * r` conjugate tori. -/
theorem exists_word_pointGroup (hB : B.det ≠ 0) :
    ∃ l : List (ℂ ≃+* ℂ), l.length ≤ r * r ∧ pointGroup w a B =
      {T | T.det ≠ 0 ∧ T ∈ affine (word (fun σ : ℂ ≃+* ℂ => splitTorus w a (B.map σ)) l)} := by
  obtain ⟨l, hl, he⟩ := exists_bounded_word (G := conjugates w a B)
    (fun σ => one_mem_split w a (det_map_aut σ hB)) (fun σ => prime_split w a _)
  refine ⟨l, hl, ?_⟩
  rw [pointGroup_eq_groupClosure w a hB, groupClosure, ← he]
  rfl

/-- The complex vanishing ideal of the point group is prime. -/
theorem prime_pointGroup (hB : B.det ≠ 0) : (vanishing (pointGroup w a B)).IsPrime := by
  obtain ⟨l, _, he⟩ := exists_word_pointGroup w a hB
  let G := conjugates w a B
  have hG := rational_pointGroup w a B hB
  have hsub (k : List (ℂ ≃+* ℂ)) : word G k ⊆ pointGroup w a B := by
    induction k with
    | nil => exact singleton_subset_iff.mpr hG.one_mem
    | cons i k ih =>
      rintro _ ⟨A, hA, T, hT, rfl⟩
      exact hG.mul_mem _ (conjugates_le w a hB i hA) _ (ih hT)
  have hh : vanishing (pointGroup w a B) = vanishing (word G l) :=
    le_antisymm (vanishing_le_iff.mpr ((hsub l).trans (subset_affine _)))
      (vanishing_le_iff.mpr fun _ h => (he ▸ h).2)
  rw [hh]
  exact prime_word (G := G) (fun σ => prime_split w a (B.map σ)) l

end ZilberPink.Coordinates.MatrixWords
