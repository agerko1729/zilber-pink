import ZilberPink.ACGEvaluation

/-!
# The orbit basis after scalar extension

The same integer rows span the evaluation space of
the embedded action. No density in a Hodge group
is asserted in this step.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows

open Set Coordinates ShortRows
noncomputable section

variable {Γ : Type} [Group Γ] {r d : ℕ}
    {τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]} (f : ℚ_[2] →+* ℂ)

private theorem field_le {q : ℕ} {S T : Set (Fin q → ℚ_[2])}
    (h : Submodule.span ℚ_[2] S ≤ Submodule.span ℚ_[2] T) :
    Submodule.span ℂ ((fun x => f ∘ x) '' S) ≤ Submodule.span ℂ ((fun x => f ∘ x) '' T) := by
  let M := Submodule.span ℂ ((fun x => f ∘ x) '' T)
  have he (x : Fin q → ℚ_[2]) (hx : x ∈ Submodule.span ℚ_[2] T) : f ∘ x ∈ M := by
    induction hx using Submodule.span_induction with
    | mem _ ht => exact Submodule.subset_span ⟨_,ht,rfl⟩
    | zero =>
      rw [show f ∘ (0 : Fin q → ℚ_[2]) = 0 from funext fun _ => map_zero f]
      exact M.zero_mem
    | add x y _ _ hx hy =>
      rw [show f ∘ (x + y) = f ∘ x + f ∘ y from funext fun _ => map_add f _ _]
      exact M.add_mem hx hy
    | smul c x _ hx =>
      rw [show f ∘ (c • x) = f c • (f ∘ x) from funext fun _ => map_mul f _ _]
      exact M.smul_mem _ hx
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  exact he x (h (Submodule.subset_span hx))

theorem rows_inComplex {F : Frame (Poly.width r d)} {J : Finset (Fin (Poly.width r d))}
    (h : OrbitBasis (coefficientAction τ d) F J) : BoundedRows (range (inComplex τ f)) d F.weight := by
  have he := h.fraction_field.2
  have hm := le_antisymm (field_le f he.le) (field_le f he.ge)
  have hr : (fun x => f ∘ x) '' range (toField ∘ (coefficientAction τ d).row) =
      evaluation d '' range (inComplex τ f) := by
    rw [← range_comp,← range_comp]
    exact congrArg range (funext (evaluation_field τ f d))
  rw [hr] at hm
  let U (i : Fin (Poly.width r d)) := if i ∈ J then 0 else F.cov i
  have hb (i j) : (U i j).natAbs ≤ F.weight := by
    unfold U
    split
    · simp
    exact (entry_le_height _ _).trans (F.cov_bound _)
  refine ⟨U,hb,?_⟩
  have ha (i) (hi : i ∉ J) : f ∘ F.fieldBasis J ⟨i,hi⟩ = fun j => (U i j:ℂ) := by
    funext j
    simp only [Function.comp_apply,Frame.fieldBasis,map_intCast,U,if_neg hi]
  rw [← hm]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ J
    · have hz : (fun j => (U i j:ℂ)) = 0 := by ext; simp [U,hi]
      change (fun j => (U i j:ℂ)) ∈ _
      rw [hz]
      exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨_,mem_range_self ⟨i,hi⟩,ha i hi⟩
  refine Submodule.span_mono ?_
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact ⟨i.val,(ha _ i.property).symm⟩

end
end ZilberPink.DyadicOrbit.MatrixRows
