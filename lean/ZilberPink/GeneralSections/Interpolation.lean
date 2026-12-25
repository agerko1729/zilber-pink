import ZilberPink.GeneralSections.Incidence
import ZilberPink.ModelConjugation.Directions
import ZilberPink.Plucker

/-! # Interpolating at two or three distinct points -/

namespace ZilberPink.Coordinates.LinearDegree
open Set HorizontalDimension MvPolynomial
noncomputable section

variable {B : ModelObj} {Y : Subvariety B.X} {m n : ℕ}

open ModelConjugation.Secants (pair)

private def minor (B : ModelObj) (a b : Fin B.n) : Vec (B.product B).n :=
  Pi.single (Segre.index a b) 1 - Pi.single (Segre.index b a) 1

private theorem minor_eval (a b : Fin B.n) (u x : B.X) :
    minor B a b ⬝ᵥ (B.product B).M.rep (pair B u x) =
      B.M.rep u a * B.M.rep x b - B.M.rep u b * B.M.rep x a := by
  let w : Vec (B.n * B.n) := (B.product B).M.rep (pair B u x)
  change (Pi.single (Segre.index a b) (1 : ℂ) - Pi.single (Segre.index b a) (1 : ℂ)) ⬝ᵥ w = _
  rw [sub_dotProduct]
  simp only [single_dotProduct, one_mul]
  exact congrArg₂ (· - ·) (B.M.segre_rep_index B.M (pair B u x) a b)
    (B.M.segre_rep_index B.M (pair B u x) b a)

private theorem exists_minor {u x : B.X} (hne : u ≠ x) :
    ∃ a b, a ≠ b ∧ minor B a b ⬝ᵥ (B.product B).M.rep (pair B u x) ≠ 0 := by
  obtain ⟨b, hb⟩ := Segre.exists_nonzero (B.M.nonzero x)
  by_contra! hn
  let c := B.M.rep u b / B.M.rep x b
  have he : B.M.rep u = c • B.M.rep x := by
    funext a
    change _ = B.M.rep u b / B.M.rep x b * B.M.rep x a
    rw [div_mul_eq_mul_div, eq_div_iff hb]
    by_cases h : a = b
    · rw [h]
    exact sub_eq_zero.mp ((minor_eval a b u x).symm.trans (hn a b h))
  have hc : c ≠ 0 := fun e => B.M.nonzero u (by rw [he, e, zero_smul])
  exact hne (B.M.injective _ _ _ hc he)

end
end ZilberPink.Coordinates.LinearDegree

namespace ZilberPink.Coordinates.LinearDegree
open Set HorizontalDimension MvPolynomial
noncomputable section

variable {B : ModelObj} {Y : Subvariety B.X} {m n : ℕ}

open ModelConjugation.Secants (pair)

/-- A polynomial obstruction for incidences off the diagonal. -/
theorem pair_obstruction (B : ModelObj) {m : ℕ} {T : Subvariety (B.product B).X}
    (hd : sdim T < (2*m : ℕ)) :
    ∃ p : Pol m B.n, p ≠ 0 ∧ ∀ v : Rows m B.n, ∀ u ∈ planes B v, ∀ x ∈ planes B v,
      u ≠ x → pair B u x ∈ (T : Set (B.product B).X) → eval v p = 0 := by
  let A (z : (B.product B).X) : Matrix (Fin 2) (Fin B.n) ℂ := ![B.M.rep z.fst, B.M.rep z.snd]
  have he (q : Fin 2 → Fin B.n) (z : (B.product B).X) :
      ((A z).submatrix id q).det = minor B (q 0) (q 1) ⬝ᵥ (B.product B).M.rep z := by
    rw [Matrix.det_fin_two]
    exact (minor_eval (q 0) (q 1) z.fst z.snd).symm
  obtain ⟨p, hp, h⟩ := minor_obstruction (B := B.product B) A (fun q => ⟨_, he q⟩) hd
  refine ⟨p, hp, fun v u hu x hx hn ht => ?_⟩
  obtain ⟨a, b, _, hne⟩ := exists_minor hn
  refine h v _ ht ⟨![a, b], by rw [he]; exact hne⟩ fun i => ?_
  funext j
  change A (pair B u x) j ⬝ᵥ (fun k => v (i, k)) = 0
  rw [dotProduct_comm]
  fin_cases j
  · exact hu i
  exact hx i

end
end ZilberPink.Coordinates.LinearDegree

/-!
## Common quadratic sections through three points

Two linear forms separate any one of the points from the other
two. Their product separates the squared homogeneous representatives,
including when the original points are collinear.
-/

namespace ZilberPink.Coordinates.LinearDegree
open Set
open scoped Matrix

noncomputable section

private abbrev triple (B : ModelObj) := (B.product B).product B

private theorem separate_three (B : ModelObj) {u x y : B.X} (hx : u ≠ x) (hy : u ≠ y)
    {a b c : ℂ}
    (he : ∀ i j, a * (B.M.rep u i * B.M.rep u j) + b * (B.M.rep x i * B.M.rep x j) +
        c * (B.M.rep y i * B.M.rep y j) = 0) : a = 0 := by
  obtain ⟨i, j, _, h₁⟩ := exists_minor hx
  obtain ⟨k, l, _, h₂⟩ := exists_minor hy
  rw [minor_eval] at h₁ h₂
  apply (mul_eq_zero.mp ?_).resolve_right (mul_ne_zero h₁ h₂)
  linear_combination B.M.rep x j * B.M.rep y l * he i k - B.M.rep x i * B.M.rep y l * he j k -
    B.M.rep x j * B.M.rep y k * he i l + B.M.rep x i * B.M.rep y k * he j l

private def rows (B : ModelObj) (z : (triple B).X) : Matrix (Fin 3) (Fin B.n) ℂ :=
  ![B.M.rep z.1.1, B.M.rep z.1.2, B.M.rep z.2]

private theorem minors_linear (B : ModelObj) (q : Fin 3 → Fin B.n) :
    ∃ d : Vec (triple B).n, ∀ z : (triple B).X,
      ((rows B z).submatrix id q).det = d ⬝ᵥ (triple B).M.rep z := by
  let e (i j k : Fin 3) : Vec (triple B).n :=
    Pi.single (Segre.index (Segre.index (q i) (q j)) (q k)) 1
  refine ⟨e 0 1 2 - e 0 2 1 - e 1 0 2 + e 1 2 0 + e 2 0 1 - e 2 1 0, fun z => ?_⟩
  have he (i j k : Fin 3) : e i j k ⬝ᵥ (triple B).M.rep z =
      B.M.rep z.1.1 (q i) * B.M.rep z.1.2 (q j) * B.M.rep z.2 (q k) := by
    change Pi.single _ (1 : ℂ) ⬝ᵥ (Segre.tensor (Segre.tensor _ _) _) = _
    rw [single_one_dotProduct]
    exact (Segre.tensor_index _ _ _ _).trans
      (congrArg (· * B.M.rep z.2 (q k)) (Segre.tensor_index _ _ _ _))
  simp only [Matrix.det_fin_three, sub_dotProduct, add_dotProduct, he]
  rfl

private def diagonals (B : ModelObj) (z : (triple B).X) : (triple (B.product B)).X :=
  ⟨⟨⟨z.1.1, z.1.1⟩, ⟨z.1.2, z.1.2⟩⟩, ⟨z.2, z.2⟩⟩

private theorem regular_diagonals (B : ModelObj) :
    (triple B).M.RegularInCharts (triple (B.product B)).M (diagonals B) := by
  let h := (B.product B).M.regular_fst B.M
  let f := (B.M.regular_fst B.M).comp h
  let g := (B.M.regular_snd B.M).comp h
  let k := (B.product B).M.regular_snd B.M
  exact ((f.segreMk f).segreMk (g.segreMk g)).segreMk (k.segreMk k)

private theorem exists_triple_minor (B : ModelObj) {u x y : B.X}
    (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) :
    ∃ q : Fin 3 → Fin (B.product B).n,
      ((rows (B.product B) (diagonals B ⟨⟨u, x⟩, y⟩)).submatrix id q).det ≠ 0 := by
  let M := rows (B.product B) (diagonals B ⟨⟨u, x⟩, y⟩)
  have hm : LinearIndependent ℂ M.transpose.col := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_three] at hc
    have he (j k : Fin B.n) :
        c 0 * (B.M.rep u j * B.M.rep u k) + c 1 * (B.M.rep x j * B.M.rep x k) +
          c 2 * (B.M.rep y j * B.M.rep y k) = 0 := by
      have h := congrFun hc (Segre.index j k)
      change c 0 * Segre.tensor (B.M.rep u) (B.M.rep u) (Segre.index j k) +
        c 1 * Segre.tensor (B.M.rep x) (B.M.rep x) (Segre.index j k) +
        c 2 * Segre.tensor (B.M.rep y) (B.M.rep y) (Segre.index j k) = 0 at h
      simpa only [Segre.tensor_index] using h
    fin_cases i
    · exact separate_three B hux huy he
    · exact separate_three B hux.symm hxy (a := c 1) (b := c 0) (c := c 2)
        (fun j k => by linear_combination he j k)
    · exact separate_three B huy.symm hxy.symm (a := c 2) (b := c 0) (c := c 1)
        (fun j k => by linear_combination he j k)
  by_contra! hn
  apply Plucker.minors_ne_zero hm
  ext q
  change (M.submatrix id q).transpose.det = 0
  rw [Matrix.det_transpose]
  exact hn q

/-- A generic tuple of m quadrics misses each prescribed incidence
of dimension strictly less than 3m on triples of distinct points. -/
theorem triple_obstruction (B : ModelObj) {m : ℕ} {T : Subvariety ((B.product B).product B).X}
    (hd : sdim T < (3*m : ℕ)) :
    ∃ p : Pol m (B.product B).n, p ≠ 0 ∧
      ∀ (v : Rows m (B.product B).n) (u x y : B.X),
        (⟨⟨u, x⟩, y⟩ : ((B.product B).product B).X) ∈ (T : Set ((B.product B).product B).X) → u ≠ x → u ≠ y → x ≠ y →
        (⟨u, u⟩ : (B.product B).X) ∈ planes (B.product B) v →
        (⟨x, x⟩ : (B.product B).X) ∈ planes (B.product B) v →
        (⟨y, y⟩ : (B.product B).X) ∈ planes (B.product B) v → MvPolynomial.eval v p = 0 := by
  let D := B.product B
  let hf := regular_diagonals B
  obtain ⟨p, hp, he⟩ := minor_obstruction (B := triple D) (rows D) (minors_linear D)
    ((hf.sdim_imageClosure_le T).trans_lt hd)
  refine ⟨p, hp, fun v u x y hz hux huy hxy hu hx hy => ?_⟩
  let z : (triple B).X := ⟨⟨u, x⟩, y⟩
  apply he v (diagonals B z) (subset_closure ⟨z, hz, rfl⟩) (exists_triple_minor B hux huy hxy)
  intro i
  ext j
  change rows D (diagonals B z) j ⬝ᵥ (fun k => v (i, k)) = 0
  rw [dotProduct_comm]
  fin_cases j
  · exact hu i
  · exact hx i
  · exact hy i

end
end ZilberPink.Coordinates.LinearDegree
