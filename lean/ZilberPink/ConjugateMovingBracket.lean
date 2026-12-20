import ZilberPink.ConjugateMovingBetti
import ZilberPink.GaugeCorrectionConjugate

/-!
# The comparison matrix of an arithmetic moving presentation preserves brackets
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Matrix Coordinates Infinitesimal AffineLine PathCover FilteredLine
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ}

-- The coordinate formula also appears in GaugeCorrectionConjugate.
private theorem br_map (E : IntegralEmbedding (r*r) s) (σ : ArithmeticAut) (u v : Vec s) :
    E.br ℂ (σ ∘ u) (σ ∘ v) = σ ∘ E.br ℂ u v := by
  have he : E.adjointMap ℂ (σ ∘ u) = σ.toRingHom.mapMatrix (E.adjointMap ℂ u) := by
    ext i j
    change (∑ k, (E.structureMatrix (Segre.index i j) k:ℂ) * σ (u k)) =
      σ (∑ k, (E.structureMatrix (Segre.index i j) k:ℂ) * u k)
    simp only [map_sum,map_mul,map_intCast]
  rw [← E.adjoint_mulVec,← E.adjoint_mulVec,he]
  exact funext fun i => (σ.toRingHom.map_mulVec _ _ i).symm

variable {P : Finset ℂ} {V : Variation (model P) r} {A : ℂ → Mat r}
    (x : punctured P) (C : Realization V A) (σ : ArithmeticAut)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : LogarithmicEnds P A) (hx : IsAlgebraic ℚ x.val)

def comparison := (initial x C)⁻¹ * σ.toRingHom.mapMatrix (initial x C)

theorem comparison_det : (comparison x C σ).det ≠ 0 := by
  rw [comparison,det_mul]
  exact mul_ne_zero (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr (initial_det x C))).ne_zero (initial_map_det x C σ)

include hp ha in
theorem loop_comparison (h : ArithmeticRegular P A) (γ : Path x x) :
    comparison x C σ * loop x C σ γ = returnMatrix A γ (initial x C) * comparison x C σ := by
  have hh : Horizontal P (conjugate σ A) A (fun _ => 1) := by
    intro z hz
    have ht := h.equivariant hp σ _ (off_arithmetic hp σ.symm hz)
    rw [σ.apply_symm_apply] at ht
    simpa only [mul_one,one_mul,conjugate,← ht,sub_self] using hasDerivAt_const z (1 : Mat r)
  symm
  apply Retract.returns (conjugate_analytic hp C ha σ) (fun _ h => C.analytic_connection h)
    (initial_map_det x C σ) (initial_det x C) hh _ γ
  rw [one_mul,comparison,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (initial_det x C))]

variable {z : Space P} (D : V.MonodromySplit (smooth P) z) {U : FilteredLine.Data D.s}
    (R : Realization D.moving.variation (U none))

include hp hx in
theorem comparison_bracket (h : Defined P U) (hb : ∀ z u v, R.bracket (D.E.br ℂ) z u v = bracket U (coord z) u v) :
    comparison x R σ ∈ D.E.bracketGroup := by
  let T := initial x R
  let z' := of x.val x.property
  have ht : BracketMap T (D.E.br ℂ) (bracket U x.val) :=
    fun u v => ((R.bracket_frame _ z' u v).symm).trans (hb z' _ _)
  have hf : bracket (act U σ) (σ x.val) = bracket U x.val := by
    have he (i) : act U σ i (σ x.val) = U i x.val := by
      rw [act,conjugate_apply,← (h i).equivariant hp σ _ x.property,σ.fix hx]
    funext u v
    simp only [bracket,he]
  have hu : BracketMap (σ.toRingHom.mapMatrix T) (D.E.br ℂ) (bracket U x.val) := by
    intro u v
    have hs : Function.Surjective (fun w : Vec D.s => σ ∘ w) := fun w =>
      ⟨σ.symm ∘ w,funext fun i => σ.apply_symm_apply (w i)⟩
    obtain ⟨u,rfl⟩ := hs u
    obtain ⟨v,rfl⟩ := hs v
    have he (w : Vec D.s) : (σ.toRingHom.mapMatrix T).mulVec (σ ∘ w) = σ ∘ T.mulVec w :=
      funext fun i => (σ.toRingHom.map_mulVec T w i).symm
    rw [br_map,he,he,he,← hf,bracket_acted,ht u v]
  exact ⟨comparison_det x R σ,(ht.inv (initial_det x R)).mul hu⟩

end
end ZilberPink.Fuchsian.ConjugateReturn
