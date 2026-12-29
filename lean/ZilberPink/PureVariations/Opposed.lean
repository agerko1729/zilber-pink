import ZilberPink.BoundaryPositivitySteps
import ZilberPink.FAProjector

/-!
# Polarization in terms of a single decreasing filtration

The complementary filtrations split each step into the next step and the
summand of type `(p, w-p)`. Together these summands span the space, so one
can choose a basis of vectors of pure type. This choice is pointwise.
-/

namespace ZilberPink.Coordinates.PureVariations
open Set Module Matrix SplitAnalytic FixedPart
noncomputable section

variable {r : ℕ}

/-- The conjugate of a complex subspace in the real marking. -/
def conjugate (U : Submodule ℂ (Vec r)) : Submodule ℂ (Vec r) where
  carrier := {v | star v ∈ U}
  zero_mem' := by simp
  add_mem' := by
    intro v u hv hu
    change star (v + u) ∈ U
    rw [star_add]
    exact U.add_mem hv hu
  smul_mem' := by
    intro c v hv
    change star (c • v) ∈ U
    rw [star_smul]
    exact U.smul_mem _ hv

/-- A finite decreasing filtration opposed to its complex conjugate in weight `w`. -/
structure IsOpposed (w : ℤ) (F : ℤ → Submodule ℂ (Vec r)) : Prop where
  antitone : Antitone F
  exhaustive : ∃ p, F p = ⊤
  separated : ∃ p, F p = ⊥
  complementary : ∀ p, IsCompl (F p) (conjugate (F (w + 1 - p)))

/-- The filtration form of the Hodge–Riemann relations, with the sign convention
of `Polarized`. -/
structure IsPolarized (w : ℤ) (F : ℤ → Submodule ℂ (Vec r))
    (Q : Matrix (Fin r) (Fin r) ℚ) : Prop where
  opposed : IsOpposed w F
  nondegenerate : Q.det ≠ 0
  parity : ∀ i j, Q i j = (-1 : ℚ) ^ w * Q j i
  isotropic : ∀ p v u, v ∈ F p → u ∈ F (w + 1 - p) → pairing Q v u = 0
  positive : ∀ p v, v ∈ F p → star v ∈ F (w - p) → v ≠ 0 →
    0 < (Complex.I ^ (2 * p - w) * pairing Q v (star v)).re

variable {w : ℤ} {F : ℤ → Submodule ℂ (Vec r)} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

/-- Recover the Hodge summand as an intersection of opposite steps. -/
def summand (w : ℤ) (F : ℤ → Submodule ℂ (Vec r)) (p : ℤ) : Submodule ℂ (Vec r) :=
  F p ⊓ conjugate (F (w - p))

theorem IsOpposed.split (h : IsOpposed w F) (p : ℤ) :
    F p = F (p + 1) ⊔ summand w F p := by
  have hc := (h.complementary (p + 1)).sup_eq_top
  rw [add_sub_add_right_eq_sub] at hc
  have hl : F (p + 1) ≤ F p := h.antitone (by omega)
  refine le_antisymm ?_ (sup_le hl inf_le_left)
  intro v hv
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp
    (show v ∈ F (p + 1) ⊔ conjugate (F (w - p)) by rw [hc]; trivial)
  have hm : y ∈ F p := by
    rw [← he] at hv
    simpa using (F p).sub_mem hv (hl hx)
  exact Submodule.mem_sup.mpr ⟨x, hx, y, ⟨hm, hy⟩, he⟩

theorem IsOpposed.span_summands (h : IsOpposed w F) :
    Submodule.span ℂ {v | ∃ p, v ∈ summand w F p} = ⊤ := by
  let S := Submodule.span ℂ {v | ∃ p, v ∈ summand w F p}
  obtain ⟨u, hu⟩ := h.separated
  have hs (n : ℕ) : F (u - (n : ℤ)) ≤ S := by
    induction n with
    | zero => simp [hu]
    | succ n ih =>
      rw [h.split, show u - (↑(n + 1) : ℤ) + 1 = u - n by omega]
      exact sup_le ih (fun _ hv => Submodule.subset_span ⟨_, hv⟩)
  obtain ⟨l, hl⟩ := h.exhaustive
  exact top_unique (hl ▸ (h.antitone (by omega : u - (u - l).toNat ≤ l)).trans (hs _))

private theorem IsOpposed.exists_columns (h : IsOpposed w F) :
    ∃ (a : Fin r → ℤ) (B : Mat r), B.det ≠ 0 ∧ ∀ i, B.col i ∈ summand w F (a i) := by
  let b := Basis.ofSpan h.span_summands.ge
  letI := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivFinOfCardEq ((finrank_eq_card_basis b).symm.trans
    (show finrank ℂ (Vec r) = r by simp [Vec]))
  let c := b.reindex e
  let B : Mat r := fun i j => c j i
  have hd : B.det ≠ 0 := ((isUnit_iff_isUnit_det B).mp
    (linearIndependent_cols_iff_isUnit.mp (show LinearIndependent ℂ B.col from c.linearIndependent))).ne_zero
  have hc (i : Fin r) : ∃ p, B.col i ∈ summand w F p :=
    Basis.ofSpan_subset h.span_summands.ge ⟨_, (b.reindex_apply e i).symm⟩
  choose a ha using hc
  exact ⟨a, B, hd, ha⟩

private theorem columns_le {U : Submodule ℂ (Vec r)} {S : Set (Fin r)}
    (h : ∀ i ∈ S, B.col i ∈ U) : columnSpace B S ⊆ (U : Set _) := by
  rintro _ ⟨u, hu, rfl⟩
  have he : B.mulVec u = ∑ i, u i • B.col i := by
    funext k
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [he]
  apply U.sum_mem
  intro i _
  by_cases hi : i ∈ S
  · exact U.smul_mem _ (h i hi)
  simp [hu i hi]

/-- A basis of vectors of pure type recovers both the filtration and the splitting. -/
theorem IsOpposed.frame (h : IsOpposed w F) (hd : B.det ≠ 0)
    (hc : ∀ i, B.col i ∈ summand w F (a i)) :
    (∀ p, step a B p = (F p : Set _)) ∧ (∀ p, piece a B p = (summand w F p : Set _)) := by
  have high (p : ℤ) : step a B p ⊆ (F p : Set _) :=
    columns_le (fun i hi => h.antitone hi (hc i).1)
  have low (p : ℤ) (v : Vec r) :
      v - (projector a B p).mulVec v ∈ conjugate (F (w + 1 - p)) := by
    apply columns_le (S := {i | a i < p}) _ (projection_residual hd a p v)
    intro i hi
    change a i < p at hi
    exact h.antitone (by omega : w + 1 - p ≤ w - a i) (hc i).2
  have fixes (p : ℤ) (v : Vec r) (hv : v ∈ F p) : (projector a B p).mulVec v = v := by
    have hs := (F p).sub_mem hv (high p (projection_mem a B p v))
    exact (sub_eq_zero.mp (Submodule.disjoint_def.mp (h.complementary p).disjoint _ hs (low p v))).symm
  have kills (p : ℤ) (v : Vec r) (hv : v ∈ conjugate (F (w + 1 - p))) :
      (projector a B p).mulVec v = 0 := by
    apply Submodule.disjoint_def.mp (h.complementary p).disjoint _ (high p (projection_mem a B p v))
    simpa using (conjugate (F (w + 1 - p))).sub_mem hv (low p v)
  constructor
  · intro p
    exact Subset.antisymm (high p) (fun v hv => fixes p v hv ▸ projection_mem a B p v)
  intro p
  refine Subset.antisymm (columns_le ?_) ?_
  · intro i hi
    rw [← show a i = p from hi]
    exact hc i
  intro v hv
  have ht : v ∈ conjugate (F (w + 1 - (p + 1))) := by
    rw [add_sub_add_right_eq_sub]
    exact hv.2
  have hv' := hodgeComponent_mem a B v p
  rwa [component_eq, fixes p v hv.1, kills (p + 1) v ht, sub_zero] at hv'

theorem IsPolarized.exists_frame (h : IsPolarized w F Q) :
    ∃ (a : Fin r → ℤ) (B : Mat r), Polarized w a Q B ∧ ∀ p, step a B p = (F p : Set _) := by
  obtain ⟨a, B, hd, hc⟩ := h.opposed.exists_columns
  obtain ⟨hs, hp⟩ := h.opposed.frame hd hc
  have hr : ∀ p v, v ∈ piece a B p → star v ∈ piece a B (w - p) := by
    intro p v hv
    rw [hp] at hv ⊢
    change star v ∈ F (w - p) ∧ star (star v) ∈ F (w - (w - p))
    rw [star_star, sub_sub_cancel]
    exact ⟨hv.2, hv.1⟩
  have hi : BoundaryPositivity.Isotropic w a Q B := by
    intro p v u hv hu
    rw [hs] at hv hu
    exact h.isotropic p v u hv hu
  refine ⟨a, B, ⟨hd, h.nondegenerate, h.parity, hr, hi.orthogonal hr, ?_⟩, hs⟩
  intro p v hv
  rw [hp] at hv
  exact h.positive p v hv.1 hv.2

theorem isPolarized_of_frame (h : Polarized w a Q B) (hs : ∀ p, step a B p = (F p : Set _)) :
    IsPolarized w F Q := by
  have hm (p : ℤ) (v : Vec r) : v ∈ F p ↔ v ∈ step a B p := by rw [hs]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, h.nondegenerate, h.parity, ?_, ?_⟩
  · intro p q hp v hv
    obtain ⟨u, hu, he⟩ := (hm q v).mp hv
    exact (hm p v).mpr ⟨u, fun i hi => hu i (fun hq => hi (hp.trans hq)), he⟩
  · obtain ⟨l, hl⟩ := (Set.finite_range a).bddBelow
    refine ⟨l, top_unique fun v _ => (hm l v).mpr ?_⟩
    exact (mem_step_iff a B (isUnit_iff_ne_zero.mpr h.basis) l v).mpr
      (fun i hi => (hi (hl (mem_range_self i))).elim)
  · obtain ⟨u, hu⟩ := (Set.finite_range a).bddAbove
    refine ⟨u + 1, bot_unique fun v hv => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (hm (u + 1) v).mp hv
    have he : x = 0 := by
      funext i
      have hi : a i ≤ u := hu (mem_range_self i)
      exact hx i (by change ¬ u + 1 ≤ a i; omega)
    rw [he, mulVec_zero]
    exact Submodule.zero_mem _
  · intro p
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (top_unique ?_)⟩
    · intro v hv hv'
      have he := projector_kills a B h p ((hm _ _).mp hv')
      rwa [star_star, projector_fixes a B h.basis p ((hm p v).mp hv)] at he
    intro v _
    apply Submodule.mem_sup.mpr
    refine ⟨_, (hm p _).mpr (projection_mem a B p v), _, ?_, projection_complement h p v⟩
    change star (star _) ∈ F _
    rw [star_star]
    exact (hm _ _).mpr (projection_mem a B _ _)
  · intro p v u hv hu
    have ht := projection_residual h.basis a p (star u)
    rw [projector_kills a B h p ((hm _ _).mp hu), sub_zero] at ht
    simpa only [star_star] using (opposite_orthogonal h ((hm _ _).mp hv) ht).2
  intro p v hv hc
  exact h.positive p v ((h.piece_iff_steps p v).mpr ⟨(hm _ _).mp hv, (hm _ _).mp hc⟩)

/-- Equivalence of the opposed-filtration and splitting-frame definitions,
including the zero-dimensional case. -/
theorem isPolarized_iff (w : ℤ) (F : ℤ → Submodule ℂ (Vec r))
    (Q : Matrix (Fin r) (Fin r) ℚ) :
    IsPolarized w F Q ↔
      ∃ (a : Fin r → ℤ) (B : Mat r), Polarized w a Q B ∧ ∀ p, step a B p = (F p : Set _) :=
  ⟨IsPolarized.exists_frame, fun ⟨_, _, h, hs⟩ => isPolarized_of_frame h hs⟩

end
end ZilberPink.Coordinates.PureVariations
