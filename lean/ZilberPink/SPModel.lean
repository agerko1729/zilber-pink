import ZilberPink.SPCone

/-!
# Product of two quasi-projective models

Closed sets are pulled back from the Segre coordinates. Thus
the topology includes equations involving both factors.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Segre

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    (M : ProjectiveModel X n) (N : ProjectiveModel T m)

/-- Pairs with their own Zariski topology. -/
@[ext] structure Product (M : ProjectiveModel X n) (N : ProjectiveModel T m) where
  fst : X
  snd : T

def productRep (u : M.Product N) : Vec (n*m) := tensor (M.rep u.fst) (N.rep u.snd)

private def productClosed : Set (Set (M.Product N)) :=
  {A | ∃ C, AlgebraicCone C ∧ A = M.productRep N ⁻¹' C}

instance : TopologicalSpace (M.Product N) :=
  TopologicalSpace.ofClosed (M.productClosed N) ⟨∅, AlgebraicCone.empty, rfl⟩
    (by
      intro A hA
      choose C hC he using fun i : ↥A => hA i.property
      refine ⟨⋂ i, C i, AlgebraicCone.iInter hC, ?_⟩
      rw [sInter_eq_iInter, preimage_iInter]
      exact iInter_congr he)
    (by
      rintro _ ⟨C, hc, rfl⟩ _ ⟨D, hd, rfl⟩
      exact ⟨C ∪ D, hc.union hd, rfl⟩)

private theorem product_injective (u v : M.Product N) (c : ℂ) (hc : c ≠ 0)
    (he : M.productRep N u = c • M.productRep N v) : u = v := by
  have h (i j) : M.rep u.fst i * N.rep u.snd j = c * (M.rep v.fst i * N.rep v.snd j) := by
    simpa only [productRep, tensor_index, Pi.smul_apply, smul_eq_mul] using congrFun he (index i j)
  obtain ⟨i, hi⟩ := exists_nonzero (M.nonzero u.fst)
  obtain ⟨j, hj⟩ := exists_nonzero (N.nonzero u.snd)
  have hm : M.rep v.fst i ≠ 0 ∧ N.rep v.snd j ≠ 0 :=
    mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (h i j ▸ mul_ne_zero hi hj)).2
  apply Product.ext
  · refine M.injective _ _ (c * N.rep v.snd j / N.rep u.snd j) (div_ne_zero (mul_ne_zero hc hm.2) hj) ?_
    funext l
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, h]
    ring
  · refine N.injective _ _ (c * M.rep v.fst i / M.rep u.fst i) (div_ne_zero (mul_ne_zero hc hm.1) hi) ?_
    funext l
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm _ (M.rep u.fst i), h, mul_assoc]

private theorem product_locallyClosed :
    ∃ C D : Set (Vec (n*m)), AlgebraicCone C ∧ AlgebraicCone D ∧
      ∀ v ≠ 0, v ∈ C \ D ↔ ∃ u, ∃ a : ℂ, a ≠ 0 ∧ v = a • M.productRep N u := by
  obtain ⟨C, D, hc, hd, hM⟩ := M.locallyClosed
  obtain ⟨E, F, he, hf, hN⟩ := N.locallyClosed
  let L := decomposable n m ∩ columns m C ∩ rows n E
  let R := columns m D ∪ rows n F
  refine ⟨L, R, (algebraic_decomposable.inter (algebraic_columns hc)).inter (algebraic_rows he),
    (algebraic_columns hd).union (algebraic_rows hf), fun v hv => ?_⟩
  have hh {x : Vec n} {y : Vec m} (hx : x ≠ 0) (hy : y ≠ 0) :
      tensor x y ∈ L \ R ↔ x ∈ C \ D ∧ y ∈ E \ F := by
    simp only [L, R, mem_diff, mem_inter_iff, mem_union, tensor_decomposable, true_and,
      mem_columns hc hx hy, mem_columns hd hx hy, mem_rows he hx hy, mem_rows hf hx hy, not_or]
    tauto
  constructor
  · intro h
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_factors hv h.1.1.1
    obtain ⟨h₁, h₂⟩ := (hh hx hy).mp h
    obtain ⟨u, a, ha, rfl⟩ := (hM x hx).mp h₁
    obtain ⟨t, b, hb, rfl⟩ := (hN y hy).mp h₂
    exact ⟨⟨u,t⟩, a*b, mul_ne_zero ha hb, tensor_smul ..⟩
  · rintro ⟨u, a, ha, rfl⟩
    have heq : a • M.productRep N u = tensor (a • M.rep u.fst) (N.rep u.snd) := by
      simpa only [productRep, one_smul, mul_one] using (tensor_smul (M.rep u.fst) (N.rep u.snd) a 1).symm
    rw [heq]
    have hx := smul_ne_zero ha (M.nonzero u.fst)
    have hy := N.nonzero u.snd
    exact (hh hx hy).mpr ⟨(hM _ hx).mpr ⟨_, _, ha, rfl⟩, (hN _ hy).mpr ⟨_, 1, one_ne_zero, (one_smul _ _).symm⟩⟩

/-- The product embedded by all pairwise products of homogeneous coordinates. -/
def segre : ProjectiveModel (M.Product N) (n*m) where
  rep := M.productRep N
  nonzero x := tensor_ne (M.nonzero x.fst) (N.nonzero x.snd)
  injective := M.product_injective N
  locallyClosed := M.product_locallyClosed N
  closed_iff A := by
    rw [← isOpen_compl_iff]
    change Aᶜᶜ ∈ M.productClosed N ↔ _
    rw [compl_compl]
    rfl

theorem segre_rep_index (u : M.Product N) (i : Fin n) (j : Fin m) :
    (M.segre N).rep u (index i j) = M.rep u.fst i * N.rep u.snd j := tensor_index ..

theorem segre_chart (u : M.Product N) (i : Fin n) (j : Fin m) :
    (M.segre N).chart (index i j) u = tensor (M.chart i u.fst) (N.chart j u.snd) := by
  apply Segre.ext
  intro k l
  simp only [chart, tensor_index, segre_rep_index, div_mul_div_comm]

end ZilberPink.Coordinates.ProjectiveModel
