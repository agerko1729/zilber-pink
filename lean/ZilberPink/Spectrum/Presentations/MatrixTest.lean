import ZilberPink.Spectrum.Presentations.Variables
import ZilberPink.Spectrum.Volumes.Correction

/-!
# Reading a scored matrix as a presentation

The flags are the numbered copies of the generators. Every
cloud leg carries the same flag, and the hub carries a scalar
row and a coordinate within that row. This identifies the
matrix test of Appendix A with the assigned rows in §B2 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open Thermal Thermal.Matrices
noncomputable section
variable {κ γ I : Type} {q d l : ℕ}

namespace Presentation
variable (D : κ → Type) (e : (∀ j, D j) ≃ Fin d)
    (W : γ → Matrix (Fin d) (Fin d) ℂ) (μ : γ → Type) (σ : Sigma μ ≃ Fin l)
    (ρ : I ≃ Fin q × Fin d) (a : Matrix (Fin q) (Fin l) ℚ) (s : Fin l → ℝ) (τ : ℝ)

def testGenerator (t : γ) : Matrix (Fin d) (∀ j, D j) ℂ := fun i x => W t i (e x)

def testRows : Matrix I (Register (fun _ => Fin d) μ) ℂ := fun r x =>
  if (ρ r).2 = x.2 then (a (ρ r).1 (σ x.1) : ℂ) * Real.exp (s (σ x.1)/τ) else 0

def testMatrix : Mat q d l := scored (Rows.original a (fun j => W (σ.symm j).1)) s τ

theorem testMatrix_map {K : Type} [Field K] [CharZero K] (φ : K →+* ℂ)
    (V : γ → Matrix (Fin d) (Fin d) K) :
    testMatrix (fun t => (V t).map φ) μ σ a s τ =
      scored ((Rows.original a (fun j => V (σ.symm j).1)).map φ) s τ := by
  ext i j
  simp [testMatrix,scored,Rows.original]

private def wordOne (A : Type) : A ≃ (Fin 1 → A) where
  toFun a _ := a
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := funext fun i => congrArg x (Subsingleton.elim 0 i)

variable [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype γ] [Fintype I]
    [∀ j, Fintype (D j)] [∀ t, Fintype (μ t)]
local notation "X" => fun _ : γ => Fin d
local notation "E" => fun _ : γ => D
local notation "P" => copies X E (testGenerator D e W) μ
local notation "G" => testRows μ σ ρ a s τ
local notation "T" => Thermal.power (testMatrix W μ σ a s τ) 1

theorem test_relabel : (Raw.rows (Alphabet E μ) (G * P)).Relabel (Raw.box D e T) := by
  classical
  let u := ρ.trans (wordOne _)
  let v j := (Equiv.sigmaEquivProd (Sigma μ) (D j)).trans
    ((σ.trans (wordOne _)).prodCongr (wordOne (D j)))
  refine ⟨Option.rec u v,fun x => ?_⟩
  let r : I := x none
  let y : ∀ j, Alphabet E μ j := fun j => x (some j)
  let z : (Raw.box D e T).Index := Option.rec (u r) (fun j => v j (y j))
  change (G * P) r y = (Raw.box D e T).val z
  have ho (t : Sigma μ) (k : Fin d) (ht : ¬ ∀ j, (y j).1 = t) : (P) ⟨t,k⟩ y = 0 := by
    obtain ⟨j,hj⟩ := not_forall.mp ht
    exact stackRows_off (fun _ => Fin d) (fun _ => D) (fun t => testGenerator D e W t.1) t k y j hj
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  by_cases h : ∃ t : Sigma μ, ∀ j, (y j).1 = t
  · obtain ⟨t,ht⟩ := h
    have hz (j) : (z (some j)).1 = fun _ => σ t := by
      change (fun _ => σ (y j).1) = _
      rw [ht]
    rw [Raw.box_eval D e T z _ hz,Fintype.sum_eq_single t]
    · let b := fun j => (y j).2
      have hy : y = tagAt (fun _ : Sigma μ => D) t b := by
        funext j
        exact congrArg (fun w => (⟨w,b j⟩ : Alphabet E μ j)) (ht j)
      have hp k : (P) ⟨t,k⟩ y = W t.1 k (e b) := by
        rw [hy]
        exact stackRows_at (fun _ => Fin d) (fun _ => D) (fun t => testGenerator D e W t.1) t k b
      simp only [testRows,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,
        hp,Thermal.power,Fin.prod_univ_one,testMatrix,scored,Rows.original,σ.symm_apply_apply]
      exact (mul_assoc _ _ _).trans (mul_left_comm _ _ _)
    intro t' hne
    have hn : ¬ ∀ j, (y j).1 = t' := fun he =>
      hne ((he (Classical.arbitrary κ)).symm.trans (ht _))
    simp [ho t' _ hn]
  have hz : ¬ ∃ w, ∀ j, (z (some j)).1 = w := by
    rintro ⟨w,hw⟩
    exact h ⟨σ.symm (w 0),fun j => σ.eq_symm_apply.mpr (congrFun (hw j) 0)⟩
  rw [Raw.box_off D e T z hz]
  exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun k _ =>
    mul_eq_zero_of_right _ (ho t k (fun ht => h ⟨t,ht⟩))

end Presentation

namespace Adelic.Evaluation
open NumberField Filter Presentation
open scoped Topology
variable {K : Type} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {w : Config ℂ → ℝ} {F : ModularFamily K w} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ w C)
    [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ) (v : InfinitePlace K)

theorem hubLog_relabel {X Y : Raw (Option κ) ℂ} (he : X.Relabel Y) :
    U.hubLog ht hw (Placement.plane h) v X = U.hubLog ht hw (Placement.plane h) v Y := by
  have hn : Fintype.card (X.site none) = Fintype.card (Y.site none) := by
    obtain ⟨e,_⟩ := he
    exact Fintype.card_congr (e none)
  funext r
  rw [hubLog,hubLog,hn,U.complex_relabel ht hw ((Placement.plane h).config r) v he]

variable [Fintype γ] [Fintype I] (D : κ → Type) [∀ j, Fintype (D j)]
    (e : (∀ j, D j) ≃ Fin d) (W : γ → Matrix (Fin d) (Fin d) ℂ)
    (μ : γ → Type) [∀ t, Fintype (μ t)] (σ : Sigma μ ≃ Fin l)
    (ρ : I ≃ Fin q × Fin d) (a : Matrix (Fin q) (Fin l) ℚ) (s : Fin l → ℝ)
local notation "E" => fun _ : γ => D
local notation "X" => Raw.rows (Alphabet E μ)
  (testRows μ σ ρ a s τ * copies (fun _ => Fin d) E (testGenerator D e W) μ)
local notation "L" => U.matrixLog ht hw h D e v (testMatrix W μ σ a s τ)

theorem hubLog_test : U.hubLog ht hw (Placement.plane h) v X = L :=
  U.hubLog_relabel ht hw h v (test_relabel D e W μ σ ρ a s τ)

theorem hubVolume_test {c : ℝ} (hc : Tendsto L atTop (𝓝 c)) :
    U.hubVolume ht hw (Placement.plane h) v X = c := by
  rw [hubVolume,U.hubLog_test]
  exact hc.limUnder_eq

end Adelic.Evaluation
end
end ZilberPink.Spectrum
