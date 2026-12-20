import ZilberPink.ConjugateTannakaBlock
import ZilberPink.ConjugateMovingBracket
import ZilberPink.PowerTraceAlgebra

/-!
# A finite-dimensional coefficient comparison for arbitrary families of weights
-/

namespace ZilberPink.Fuchsian.IntegralSystem

open Matrix Set Coordinates AffineLine PathCover Infinitesimal ConjugateReturn HodgeSum Tannakian
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {x : punctured P} {r s : ℕ} (S : IntegralSystem x r) (T : IntegralSystem x s)
local notation "G" => FundamentalGroup (punctured P) x

def CoefficientsFG := ∀ j, (Submodule.span ℂ (range fun σ => entry (S.actedRep σ) j)).FG

theorem coefficientsFG_of_arithmetic {A : ℂ → Mat r} {V : Variation (model P) r}
    (C : Realization V A) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : LogarithmicEnds P A) (h : ArithmeticRegular P A) :
    (ofRealization x C hp ha).CoefficientsFG := by
  let R := ofRealization x C hp ha
  let W := Submodule.span ℂ (range (entry R.betti))
  have hW : W.FG := Submodule.fg_span (finite_range _)
  intro i
  refine hW.of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨σ,rfl⟩
  let L := ConjugateReturn.comparison x C σ
  have he (g : G) : R.actedRep σ g = L⁻¹ * R.betti g * L := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (.mk γ) = g at hγ
    subst g
    rw [actedRep,betti,returnRep_loop,returnRep_loop]
    change loop x C σ γ = L⁻¹ * returnMatrix A γ (initial x C) * L
    rw [mul_assoc,← loop_comparison x C σ hp ha h,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (comparison_det x C σ))]
  let X := fun g => R.betti (if i.1 then g else g⁻¹)
  have hX (j k) : (fun g => X g j k) ∈ W := Submodule.subset_span (mem_range_self (i.1,j,k))
  have hk : entry (R.actedRep σ) i = fun g => (L⁻¹ * X g * L) i.2.1 i.2.2 :=
    funext fun _ => congrArg (fun B : Mat r => B i.2.1 i.2.2) (he _)
  change entry (R.actedRep σ) i ∈ W
  rw [hk]
  exact sandwich_mem W X hX L⁻¹ L _ _

theorem plus_fg (hS : S.CoefficientsFG) (hT : T.CoefficientsFG) : (S.plus T).CoefficientsFG := by
  have hz : (Submodule.span ℂ (range fun _ : ArithmeticAut => fun _ : G => (0:ℂ))).FG :=
    Submodule.fg_span ((finite_singleton (fun _ : G => (0:ℂ))).subset (by rintro _ ⟨_,rfl⟩;rfl))
  rintro ⟨b,i,j⟩
  change (Submodule.span ℂ (range fun σ g => (S.plus T).actedRep σ (if b then g else g⁻¹) i j)).FG
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp only [plus_acted,block_ll,block_lr,block_rl,block_rr]
  · exact hS (b,_,_)
  · exact hz
  · exact hz
  · exact hT (b,_,_)

theorem left_le_plus : coefficients S.betti ≤ coefficients (S.plus T).betti := by
  apply Algebra.adjoin_le
  rintro _ ⟨⟨b,i,j⟩,rfl⟩
  have he : entry S.betti (b,i,j) = entry (S.plus T).betti (b,Fin.castAdd s i,Fin.castAdd s j) := by
    funext g
    simp only [entry,plus_betti,block_ll]
  rw [he]
  exact entry_mem _ _

theorem right_le_plus : coefficients T.betti ≤ coefficients (S.plus T).betti := by
  apply Algebra.adjoin_le
  rintro _ ⟨⟨b,i,j⟩,rfl⟩
  have he : entry T.betti (b,i,j) = entry (S.plus T).betti (b,Fin.natAdd r i,Fin.natAdd r j) := by
    funext g
    simp only [entry,plus_betti,block_rr]
  rw [he]
  exact entry_mem _ _

theorem exists_joint {I : Type} {d : I → ℕ} (V : ∀ i, Variation (model P) (d i))
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : ∀ i, ArithmeticConnection (V i)) {f : G → ℂ}
    (hf : f ∈ joint (fun i => (V i).loopMatrices (classicalLine P) x)) :
    ∃ (n : ℕ) (R : IntegralSystem x n), R.CoefficientsFG ∧ f ∈ coefficients R.betti := by
  unfold joint at hf
  induction hf using Algebra.adjoin_induction with
  | mem _ hj =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hj
    obtain ⟨A,hA,hB,⟨C⟩⟩ := ha i
    refine ⟨_,ofRealization x C hp hB,coefficientsFG_of_arithmetic C hp hB hA,?_⟩
    rw [betti_eq]
    exact entry_mem _ _
  | algebraMap c =>
    obtain ⟨A,hA,hB,⟨C⟩⟩ := ArithmeticConnection.of_rank_le_two hp (emptyVariation (model P) 0) (Nat.zero_le _)
    exact ⟨_,ofRealization x C hp hB,coefficientsFG_of_arithmetic C hp hB hA,(Tannakian.coefficients _).algebraMap_mem c⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨_,U,hu,hf⟩ := h₁
    obtain ⟨_,W,hw,hg⟩ := h₂
    exact ⟨_,U.plus W,U.plus_fg W hu hw,(Tannakian.coefficients _).add_mem (U.left_le_plus W hf) (U.right_le_plus W hg)⟩
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨_,U,hu,hf⟩ := h₁
    obtain ⟨_,W,hw,hg⟩ := h₂
    exact ⟨_,U.plus W,U.plus_fg W hu hw,(Tannakian.coefficients _).mul_mem (U.left_le_plus W hf) (U.right_le_plus W hg)⟩

end
end ZilberPink.Fuchsian.IntegralSystem
