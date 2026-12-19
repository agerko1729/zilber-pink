import ZilberPink.RationalEquations
import ZilberPink.DiskFineClosure

/-!
# Separating over a number field by adjoining its embeddings as coordinates
-/

namespace ZilberPink.RationalEquations

open MvPolynomial Set Separation
noncomputable section

variable {I : Type} (E : CoeffField) [NumberField E] {S : Set (I → ℂ)}

private def withField (x : I → ℂ) : I ⊕ E → ℂ := Sum.elim x (algebraMap E ℂ)

private def specialize (q : MvPolynomial (I ⊕ E) ℚ) : MvPolynomial I E :=
  eval₂ ((C : E →+* MvPolynomial I E).comp (algebraMap ℚ E)) (Sum.elim X C) q

omit [NumberField E] in
private theorem eval_specialize (x : I → ℂ) (q : MvPolynomial (I ⊕ E) ℚ) :
    eval₂ (algebraMap E ℂ) x (specialize E q) = eval₂ (algebraMap ℚ ℂ) (withField E x) q := by
  change eval₂Hom _ x (eval₂ _ _ q) = _
  rw [eval₂_comp_left]
  congr 1
  · ext a
    simp
  funext i
  cases i <;> simp [withField]

theorem exists_numberField_separator
    (hs : ∀ σ : ℂ ≃+* ℂ, (∀ b : E, σ (b:ℂ) = b) → ∀ w ∈ S, σ ∘ w ∈ S)
    {p : MvPolynomial I ℂ} (hp : ∀ y ∈ S, eval y p = 0) {x : I → ℂ} (hx : eval x p ≠ 0) :
    ∃ q : MvPolynomial I E, (∀ y ∈ S, eval₂ (algebraMap E ℂ) y q = 0) ∧ eval₂ (algebraMap E ℂ) x q ≠ 0 := by
  classical
  let T := {v | ∃ (σ : ℂ ≃+* ℂ) (y : I → ℂ), y ∈ S ∧ σ ∘ withField E y = v}
  have ht (σ : ℂ ≃+* ℂ) (v) (hv : v ∈ T) : σ ∘ v ∈ T := by
    obtain ⟨τ,y,hy,rfl⟩ := hv
    exact ⟨τ.trans σ,y,hy,rfl⟩
  let J := {τ : E →+* ℂ // τ ≠ algebraMap E ℂ}
  letI := Fintype.ofFinite J
  have hj (j : J) : ∃ b : E, j.val b ≠ (b:ℂ) := by
    by_contra! h
    exact j.property (RingHom.ext h)
  choose b hb using hj
  let g := fun (j : J) => (X (Sum.inr (b j)) - C (j.val (b j)) : MvPolynomial (I ⊕ E) ℂ)
  let f := rename Sum.inl p * ∏ j, g j
  have hf : ∀ v ∈ T, eval v f = 0 := by
    rintro _ ⟨σ,y,hy,rfl⟩
    rw [show f = _ * _ from rfl,map_mul,eval_rename]
    by_cases he : σ.toRingHom.comp (algebraMap E ℂ) = algebraMap E ℂ
    · change eval (σ ∘ y) p * _ = 0
      rw [hp _ (hs σ (DFunLike.congr_fun he) y hy),zero_mul]
    let j : J := ⟨_,he⟩
    have hzero : eval (σ ∘ withField E y) (g j) = 0 := by
      simp only [g,map_sub,eval_X,eval_C,sub_eq_zero]
      rfl
    rw [map_prod,Finset.prod_eq_zero (Finset.mem_univ j) hzero,mul_zero]
  have hn : eval (withField E x) f ≠ 0 := by
    rw [show f = _ * _ from rfl,map_mul,eval_rename,map_prod]
    refine mul_ne_zero hx (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    simp only [g,map_sub,eval_X,eval_C,sub_ne_zero]
    exact (hb j).symm
  obtain ⟨q,_,h₁,h₂⟩ := exists_separator ht hf hn
  refine ⟨specialize E q,fun y hy => ?_,?_⟩
  · rw [eval_specialize]
    exact h₁ _ ⟨RingEquiv.refl _,y,hy,rfl⟩
  rwa [eval_specialize]

end
end ZilberPink.RationalEquations
