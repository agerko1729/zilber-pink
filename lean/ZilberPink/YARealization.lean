import ZilberPink.YAIntegral
import ZilberPink.YAProfinite
import ZilberPink.YASpan
import ZilberPink.YAWordBasis

/-!
# Realization of the pointed trace on the profinite completion

A positive-rank integral matrix representation, semisimple over a
characteristic-zero field, supplies the normalized continuous state.
The substitution action on the profinite completion is an input.
-/

namespace ZilberPink.Trace
noncomputable section

variable {W ι : Type} [Group W] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {H Γ : Type*} [Group Γ]

theorem exists_trace_markings (ρ : W →* Matrix ι ι ℤ) (K : Type*) [Field K] [CharZero K]
    [(Arithmetic.matrixRep (castRep ρ K)).IsSemisimpleRepresentation]
    (u : H → W) (hu : Subgroup.closure (Set.range u) = ⊤)
    (α : Γ →* MulAut (Completion W)) (hα : ∀ g, Continuous (α g)) :
    ∃ (n : ℕ) (T : Finset W) (M : Markings W (Completion W) H (Unit ⊕ Fin n) T Γ)
      (x : M.State), M.ι = eta W ∧ M.u = u ∧ M.α = α ∧
      (gram (M.ordinary x) M.w M.b).det ≠ 0 ∧
      ∀ a, coefficient (M.ordinary x) M.e a = ((ρ a).trace : ℤ_[2]) := by
  classical
  haveI := (order_finite_free ρ).1
  haveI := (order_finite_free ρ).2
  let i : ι := Classical.choice inferInstance
  let l : order ρ →ₗ[ℤ] ℤ :=
    { toFun := fun x => x.val i i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hl : l 1 = 1 := Matrix.one_apply_eq i
  obtain ⟨n,B,hB⟩ := basis_one l hl
  obtain ⟨T,b,hb,hfirst⟩ := basis_words (orderRep ρ) B _ hB (orderRep_spans ρ)
  obtain ⟨X,hX,hdet,htrace⟩ := integral_regular (orderRep ρ) B (orderTrace ρ)
    hB hb (orderTrace_nondegenerate ρ K)
  let M : Markings W (Completion W) H (Unit ⊕ Fin n) T Γ :=
    { ι := eta W
      dense := dense_eta W
      u := u
      generates := hu
      α := α
      continuous_α := hα
      e := .inl ()
      w := Subtype.val
      b := fun i j => (b i j : ℤ_[2])
      first := fun j hj => hfirst j fun he => hj (by rw [he, Int.cast_zero]) }
  obtain ⟨x,hx⟩ := M.exists_state rfl X hX
  refine ⟨n,T,M,x,rfl,rfl,rfl,?_⟩
  rw [hx]
  exact ⟨hdet,htrace⟩

end
end ZilberPink.Trace
