import ZilberPink.PeriodSectionJetsDegree
import ZilberPink.AlgebraicSpan

/-!
# Simultaneous values and first covariant derivatives of sections

The marking T is used only at the sample nodes. No
differentiability or differential equation for T is imposed.
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {Q R : PolMat r}

private theorem eval_add (Q R : PolMat r) (z : ℂ) :
    evaluate (Q+R) z = evaluate Q z + evaluate R z := map_add (Polynomial.evalRingHom z).mapMatrix Q R

private theorem eval_smul (c : ℂ) (Q : PolMat r) (z : ℂ) :
    evaluate (c • Q) z = c • evaluate Q z := Matrix.ext fun _ _ => Polynomial.eval_smul ..

private theorem diff_add (Q R : PolMat r) : derivative (Q+R) = derivative Q + derivative R :=
  Matrix.ext fun _ _ => map_add Polynomial.derivative _ _

private theorem diff_smul (c : ℂ) (Q : PolMat r) : derivative (c • Q) = c • derivative Q :=
  Matrix.ext fun _ _ => map_smul Polynomial.derivative _ _

def first (A : ℂ → Mat r) (Q : PolMat r) (z : ℂ) : Mat r :=
  evaluate (derivative Q) z - A z * evaluate Q z

abbrev Index (S : Finset ℂ) (r : ℕ) := ↥S × Bool × Fin r × Fin r

def record (S : Finset ℂ) (A T : ℂ → Mat r) : PolMat r →ₗ[ℂ] (Index S r → ℂ) where
  toFun Q i := (T i.1.val * (if i.2.1 then first A Q i.1.val else evaluate Q i.1.val)) i.2.2.1 i.2.2.2
  map_add' Q R := by
    funext ⟨z,k,i,j⟩
    cases k <;> simp only [Pi.add_apply,Bool.false_eq_true,↓reduceIte,first,diff_add,eval_add,
      mul_add,add_sub_add_comm,Matrix.add_apply]
  map_smul' c Q := by
    funext ⟨z,k,i,j⟩
    cases k <;> simp only [Pi.smul_apply,Bool.false_eq_true,↓reduceIte,first,diff_smul,eval_smul,
      mul_smul_comm,← smul_sub,Matrix.smul_apply,RingHom.id_apply]

def space (S : Finset ℂ) (a : Fin r → ℤ) (A T : ℂ → Mat r) :=
  (sections a).map (record S A T)

def AlgebraicSpace {I : Type} (U : Submodule ℂ (I → ℂ)) : Prop :=
  Submodule.span ℂ {v | v ∈ U ∧ ∀ i, IsAlgebraic ℚ (v i)} = U

theorem algebraicSpace_iff {I : Type} [Finite I] (U : Submodule ℂ (I → ℂ)) :
    AlgebraicSpace U ↔ ∀ (σ : ArithmeticAut) v, v ∈ U → σ ∘ v ∈ U := by
  constructor
  · intro h σ v hv
    rw [← h] at hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro x hx
      rw [show σ ∘ x = x from funext fun i => σ.fix (hx.2 i)]
      exact hx.1
    · rw [show σ ∘ (0 : I → ℂ) = 0 from funext fun _ => map_zero σ]
      exact U.zero_mem
    · intro x y _ _ hx hy
      rw [show σ ∘ (x+y) = σ ∘ x + σ ∘ y from funext fun _ => map_add σ _ _]
      exact U.add_mem hx hy
    intro c x _ hx
    rw [show σ ∘ (c • x) = σ c • (σ ∘ x) from funext fun _ => map_mul σ _ _]
    exact U.smul_mem _ hx
  intro h
  apply span_algebraic_of_finite_orbit U
  apply (Set.finite_singleton (U : Set (I → ℂ))).subset
  rintro _ ⟨σ,rfl⟩
  apply Set.mem_singleton_iff.mpr
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact h σ v hv
  exact fun v hv => ⟨σ.symm ∘ v,h σ.symm v hv,funext fun i => σ.apply_symm_apply (v i)⟩

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
