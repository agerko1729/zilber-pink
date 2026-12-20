import ZilberPink.ConjugateTannakaFamily
import ZilberPink.MHIndex

/-!
# Transferring a power trace identity to all conjugated systems
-/

namespace ZilberPink.Fuchsian.IntegralSystem

open Matrix Set Coordinates PathCover HodgeSum Tannakian
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {x : punctured P} {r s : ℕ} (S : IntegralSystem x r) (T : IntegralSystem x s)
local notation "G" => FundamentalGroup (punctured P) x

private def spanImage (f : Mat (r+s) → ℂ) :=
  Submodule.span ℂ (range fun σ : ArithmeticAut => f ∘ (S.plus T).actedRep σ)

private theorem inv_rep {n : ℕ} (ρ : G →* Mat n) (g : G) : (ρ g)⁻¹ = ρ g⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← map_mul,mul_inv_cancel,map_one])

theorem exists_regular (hS : S.CoefficientsFG) {u : G → ℂ} (hu : u ∈ coefficients S.betti) :
    ∃ f : Mat (r+s) → ℂ, FrameRegular f ∧ f ∘ (S.plus T).betti = u ∧
      (Submodule.span ℂ (range fun σ : ArithmeticAut => f ∘ (S.plus T).actedRep σ)).FG := by
  change ∃ f, FrameRegular f ∧ f ∘ (S.plus T).betti = u ∧ (spanImage S T f).FG
  unfold coefficients at hu
  induction hu using Algebra.adjoin_induction with
  | mem _ hj =>
    obtain ⟨⟨b,i,j⟩,rfl⟩ := hj
    let f := fun A : Mat (r+s) => (if b then A else A⁻¹) (Fin.castAdd s i) (Fin.castAdd s j)
    have hf : FrameRegular f := by
      cases b
      · exact FrameRegular.inv_entry _ _
      · exact FrameRegular.entry _ _
    have he (ρ : G →* Mat r) (τ : G →* Mat s) (ι : G →* Mat (r+s)) (h : ∀ g, ι g = block (ρ g) (τ g)) :
        f ∘ ι = entry ρ (b,i,j) := by
      funext g
      change (if b then ι g else (ι g)⁻¹) _ _ = _
      rw [inv_rep,← apply_ite ι,h,block_ll]
      rfl
    refine ⟨f,hf,he _ _ _ (S.plus_betti T),?_⟩
    have hh (σ) := he _ _ _ (S.plus_acted T σ)
    simp only [spanImage,hh]
    exact hS (b,i,j)
  | algebraMap c =>
    refine ⟨fun _ => c,FrameRegular.const c,rfl,Submodule.fg_span ?_⟩
    exact (finite_singleton (fun _ : G => c)).subset (by rintro _ ⟨_,rfl⟩;rfl)
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨f,hf,he,hf'⟩ := h₁
    obtain ⟨g,hg,hk,hg'⟩ := h₂
    refine ⟨f+g,hf.add hg,congrArg₂ (· + ·) he hk,(hf'.sup hg').of_le (Submodule.span_le.mpr ?_)⟩
    rintro _ ⟨σ,rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span (mem_range_self σ)) (Submodule.subset_span (mem_range_self σ))
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨f,hf,he,hf'⟩ := h₁
    obtain ⟨g,hg,hk,hg'⟩ := h₂
    refine ⟨f*g,hf.mul hg,congrArg₂ (· * ·) he hk,(hf'.mul hg').of_le (Submodule.span_le.mpr ?_)⟩
    rintro _ ⟨σ,rfl⟩
    exact Submodule.mul_mem_mul (Submodule.subset_span (mem_range_self σ)) (Submodule.subset_span (mem_range_self σ))

theorem power_fg (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ x.val) (hS : S.CoefficientsFG)
    {m : ℕ} (h : powerTrace m T.betti ∈ coefficients S.betti) :
    (Submodule.span ℂ (range fun σ : ArithmeticAut => powerTrace m (T.actedRep σ))).FG := by
  obtain ⟨f,hf,he,hf'⟩ := S.exists_regular T hS h
  let q := fun B : Mat (r+s) => ∑ i : Fin s, (B^m) (Fin.natAdd r i) (Fin.natAdd r i)
  have hq : FrameRegular q := FrameRegular.sum Finset.univ fun i => FrameRegular.matrix_pow m _ _
  have ht (ρ : G →* Mat r) (τ : G →* Mat s) (ι : G →* Mat (r+s)) (h : ∀ g, ι g = block (ρ g) (τ g)) :
      q ∘ ι = powerTrace m τ := by
    funext g
    change (∑ i : Fin s, (ι g ^ m) (Fin.natAdd r i) (Fin.natAdd r i)) = _
    rw [← map_pow,h]
    simp only [block_rr]
    rfl
  have hz : FrameRegular (fun A => q A - f A) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using hq.add ((FrameRegular.const (-1)).mul hf)
  have hu := (ht _ _ _ (S.plus_betti T)).trans he.symm
  have hh (σ : ArithmeticAut) : powerTrace m (T.actedRep σ) = f ∘ (S.plus T).actedRep σ := by
    rw [← ht _ _ _ (S.plus_acted T σ)]
    funext g
    apply sub_eq_zero.mp
    apply hz.zero_of_mem_closure _ _ ((S.plus T).mem_closure hp hx σ g)
    · rintro _ ⟨u,rfl⟩
      exact ((S.plus T).change u).det_left_ne_zero
    · rintro _ ⟨u,rfl⟩
      exact sub_eq_zero.mpr (congrFun hu u)
  simpa only [hh] using hf'

end
end ZilberPink.Fuchsian.IntegralSystem
