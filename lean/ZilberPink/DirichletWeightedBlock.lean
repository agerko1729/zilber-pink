import ZilberPink.DirichletWeightedSector

/-!
# Accretive block matrices encoding one derivative
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Filter Set Metric
open scoped Topology ComplexOrder Matrix.Norms.Frobenius
noncomputable section

abbrev Square (ι : Type) := Matrix ι ι ℂ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def triangle (A B : Square ι) : Square (ι ⊕ ι) := fromBlocks A B 0 A

def triangular (ι : Type) [Fintype ι] : Square ι × Square ι →L[ℝ] Square (ι ⊕ ι) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => triangle p.1 p.2
    map_add' := by intros; simp only [triangle,Prod.fst_add,Prod.snd_add,fromBlocks_add,zero_add]
    map_smul' := by intros; simp [triangle,fromBlocks_smul] }

def upper (ι : Type) [Fintype ι] : Square (ι ⊕ ι) →L[ℝ] Square ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => A.toBlocks₁₂
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

omit [DecidableEq ι] in
theorem upper_triangle (A B : Square ι) : upper ι (triangle A B) = B := rfl

theorem triangle_inv {A B : Square ι} (h : IsUnit A.det) :
    (triangle A B)⁻¹ = triangle A⁻¹ (-(A⁻¹ * B * A⁻¹)) := by
  refine Matrix.inv_eq_left_inv ?_
  simp only [triangle,fromBlocks_multiply,mul_zero,zero_mul,add_zero,zero_add,neg_mul,mul_assoc,nonsing_inv_mul _ h,
    mul_one,add_neg_cancel,fromBlocks_one]

omit [DecidableEq ι] in
theorem Accretive.triangle {A : Square ι} (h : Accretive A) : Accretive (triangle A 0) := by
  intro x hx
  let u := x ∘ Sum.inl
  let v := x ∘ Sum.inr
  have hp : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! he
    apply hx
    funext j
    rcases j with i|i
    · exact congrFun he.1 i
    exact congrFun he.2 i
  have hh (w : ι → ℂ) : 0 ≤ (star w ⬝ᵥ A.mulVec w).re := by
    by_cases he : w = 0
    · simp [he]
    exact (h w he).le
  have he : star x ⬝ᵥ (Weighted.triangle A 0).mulVec x =
      star u ⬝ᵥ A.mulVec u + star v ⬝ᵥ A.mulVec v := by
    rw [Weighted.triangle,fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add,dotProduct,Fintype.sum_sum_type]
    rfl
  rw [he,Complex.add_re]
  rcases hp with ha|hb
  · exact add_pos_of_pos_of_nonneg (h u ha) (hh v)
  exact add_pos_of_nonneg_of_pos (hh u) (h v hb)

omit [DecidableEq ι] in
theorem exists_block_sector {K S : Set (Square ι)} (hk : IsCompact K) (hp : ∀ A ∈ K, Accretive A)
    (hs : IsCompact S) : ∃ b : ℝ, 0 < b ∧ ∀ A ∈ K, ∀ B ∈ S, Sector b (triangle A (b • B)) := by
  let F := fun p : ℝ × Square ι × Square ι => triangle p.2.1 (p.1 • p.2.2)
  have hf : Continuous F := (triangular ι).continuous.comp
    (continuous_snd.fst.prodMk (continuous_fst.smul continuous_snd.snd))
  obtain ⟨b,hb,he⟩ := exists_uniform_sector (hk.prod hs) hf (fun p h => by
    simpa only [F,zero_smul] using (hp p.1 h.1).triangle)
  exact ⟨b,hb,fun A ha B hB => he (A,B) ⟨ha,hB⟩⟩

end
end ZilberPink.Energy.Dirichlet.Weighted
