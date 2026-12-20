import ZilberPink.PeriodSectionJetsAction

/-!
# Arithmetic conjugation of the marked jet space
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag
noncomputable section

variable {r : ℕ} {S : Finset ℂ} {a : Fin r → ℤ} {A T : ℂ → Mat r}

theorem conjugate_mul (σ : ArithmeticAut) (A B : ℂ → Mat r) :
    conjugate σ (fun z => A z * B z) = fun z => conjugate σ A z * conjugate σ B z :=
  funext fun _ => map_mul _ _ _

theorem first_map (σ : ArithmeticAut) (Q : PolMat r) :
    first (conjugate σ A) (mapPol σ Q) = conjugate σ (first A Q) := by
  have hd : derivative (mapPol σ Q) = mapPol σ (derivative Q) :=
    Matrix.ext fun _ _ => Polynomial.derivative_map ..
  funext z
  rw [first,hd,eval_mapPol,eval_mapPol]
  simp only [conjugate,first,map_mul,map_sub]

theorem record_map (hs : ∀ z ∈ S, IsAlgebraic ℚ z) (σ : ArithmeticAut) (Q : PolMat r) :
    record S (conjugate σ A) (conjugate σ T) (mapPol σ Q) = σ ∘ record S A T Q := by
  funext ⟨z,k,i,j⟩
  have hz := ArithmeticAut.fix σ.symm (hs _ z.property)
  change (conjugate σ T z.val * (if k then first (conjugate σ A) (mapPol σ Q) z.val
    else evaluate (mapPol σ Q) z.val)) i j = σ ((T z.val * (if k then first A Q z.val
    else evaluate Q z.val)) i j)
  rw [first_map,eval_mapPol]
  cases k <;> simp only [Bool.false_eq_true,↓reduceIte,conjugate,hz,← map_mul] <;> rfl

theorem act_mem (hs : ∀ z ∈ S, IsAlgebraic ℚ z) (σ : ArithmeticAut) {v : Index S r → ℂ}
    (hv : v ∈ space S a A T) : σ ∘ v ∈ space S a (conjugate σ A) (conjugate σ T) := by
  obtain ⟨Q,hq,rfl⟩ := hv
  exact ⟨mapPol σ Q,map_mem σ hq,record_map hs σ Q⟩

theorem algebraic_iff_eq (hs : ∀ z ∈ S, IsAlgebraic ℚ z) :
    AlgebraicSpace (space S a A T) ↔ ∀ σ : ArithmeticAut,
      space S a A T = space S a (conjugate σ A) (conjugate σ T) := by
  rw [algebraicSpace_iff]
  constructor
  · intro h σ
    apply le_antisymm
    · intro v hv
      have hk := act_mem hs σ (h σ.symm v hv)
      rwa [show σ ∘ (σ.symm ∘ v) = v from funext fun i => σ.apply_symm_apply _] at hk
    intro v hv
    have hk := act_mem hs σ.symm hv
    rw [conjugate_cancel,conjugate_cancel] at hk
    have hu := h σ _ hk
    rwa [show σ ∘ (σ.symm ∘ v) = v from funext fun i => σ.apply_symm_apply _] at hu
  intro h σ v hv
  rw [h σ]
  exact act_mem hs σ hv

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
