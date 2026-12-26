import ZilberPink.Spectrum.Presentations.Expansion
import ZilberPink.Spectrum.Presentations.Generators
import ZilberPink.Spectrum.Presentations.MatrixTest

/-!
# Joint and equation volumes of a formula

The two scalar minors can be chosen before choosing the size
of the cloud, its generators, scores or place. The limits of
the two matrix tests give the original volume of the formula.
See Appendices A and B of OpenAI, *Adelic comparison for
tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Thermal Thermal.Matrices NumberField Filter
open scoped Topology
noncomputable section
variable {γ : Type} {q p l : ℕ}

namespace Formula
variable (a : Formula γ) (σ : Sigma a.μ ≃ Fin l) (ρ : a.I ⊕ Unit ≃ Fin q) (η : a.I ≃ Fin p)

def jointMatrix := a.scalar.submatrix ρ.symm σ.symm

def equationMatrix := a.equations.submatrix η.symm σ.symm

theorem joint_minor [Fintype γ] : ∃ m, (Rows.minor (a.jointMatrix σ ρ) m).det ≠ 0 := by
  apply Rows.exists_minor
  rw [jointMatrix,Matrix.rank_submatrix,a.scalar_rank,Fintype.card_congr ρ,Fintype.card_fin]

theorem equation_minor [Fintype γ] : ∃ m, (Rows.minor (a.equationMatrix σ η) m).det ≠ 0 := by
  apply Rows.exists_minor
  rw [equationMatrix,Matrix.rank_submatrix,a.equations_rank,Fintype.card_congr η,Fintype.card_fin]

variable [Fintype γ] (d : ℕ) (s : Sigma a.μ → ℝ) (τ : ℝ)

theorem joint_test : (a.system d s τ).rows =
    testRows a.μ σ ((a.rowIndex d).trans (ρ.prodCongr (Equiv.refl _)))
      (a.jointMatrix σ ρ) (s ∘ σ.symm) τ := by
  ext i x
  rw [a.rows_apply]
  simp [testRows,jointMatrix]

theorem equation_test : Presentation.equations (a.system d s τ).rows =
    testRows a.μ σ ((a.eqIndex d).trans (η.prodCongr (Equiv.refl _)))
      (a.equationMatrix σ η) (s ∘ σ.symm) τ := by
  ext i x
  rw [a.equations_apply]
  simp [testRows,equationMatrix]

end Formula

variable {K : Type} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {w : Config ℂ → ℝ} {F : ModularFamily K w} {τ : ℝ}
    (U : Adelic.Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ w C)
    (hd : ∀ a b, w (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ) (v : InfinitePlace K)
    [Fintype γ] {d : ℕ} (D : κ → Type) [∀ j, Fintype (D j)] (e : (∀ j, D j) ≃ Fin d)
    (W : γ → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ t, (W t).det ≠ 0)

def matrixData : Data where
  K := K
  width := w
  nonneg := hw
  pair := hd
  family := F
  τ := τ
  positive := ht
  eval := U
  place := v
  κ := κ
  h := h
  γ := γ
  X _ := Fin d
  D _ := D
  generator := testGenerator D e W
  full t := by
    have hv : Full (W t) := (full_iff_surjective _).mpr
      (Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hW t))))
    exact hv.columns e

local notation "L" => U.matrixLog ht hw h D e v

include hd in
private theorem row_limit {I : Type} [Fintype I] (T : Matrix I (∀ j, D j) ℂ) (hf : Full T) :
    Tendsto (U.hubLog ht hw (Placement.plane h) v (Raw.rows D T)) atTop
      (𝓝 (U.hubVolume ht hw (Placement.plane h) v (Raw.rows D T))) := by
  rcases isEmpty_or_nonempty I with he|he
  · haveI := he
    have hz : (Raw.rows D T).val = 0 := funext fun x => isEmptyElim (show I from x none)
    have hh : U.hubLog ht hw (Placement.plane h) v (Raw.rows D T) = fun _ => 0 := by
      funext b
      unfold Adelic.Evaluation.hubLog
      rw [(U.complex_zero ht hw _ v _).mpr hz]
      change Real.log 0 - _ * Real.log (Fintype.card I) = _
      simp
    simp only [Adelic.Evaluation.hubVolume,hh]
    rw [tendsto_const_nhds.limUnder_eq]
    exact tendsto_const_nhds
  haveI := he
  exact U.fullRank_limit ht hw hd h v _ (Raw.rows_ne_of_rank D T hf) ((Raw.rows_hubRank D T).trans hf)

namespace Formula
variable (a : Formula γ) (σ : Sigma a.μ ≃ Fin l)
    (ρ : a.I ⊕ Unit ≃ Fin q) (η : a.I ≃ Fin p) (s : Sigma a.μ → ℝ)
local notation "P" => matrixData U ht hw hd h v D e W hW
local notation "B" => copies (fun _ => Fin d) (fun _ => D) (testGenerator D e W) (System.μ (a.system d s τ))
local notation "D₀" => Alphabet (fun _ => D) (System.μ (a.system d s τ))
local notation "A" => a.system d s τ
local notation "S" => testMatrix W a.μ σ (a.jointMatrix σ ρ) (s ∘ σ.symm) τ
local notation "T" => testMatrix W a.μ σ (a.equationMatrix σ η) (s ∘ σ.symm) τ

theorem joint_log :
    U.hubLog ht hw (Placement.plane h) v (Raw.rows D₀ ((A).rows * B)) = L S := by
  rw [a.joint_test σ ρ]
  exact U.hubLog_test ht hw h v D e W _ _ _ _ _

theorem equation_log :
    U.hubLog ht hw (Placement.plane h) v
      (Raw.rows D₀ (Presentation.equations ((A).rows * B))) = L T := by
  rw [equations_mul,a.equation_test σ η]
  exact U.hubLog_test ht hw h v D e W _ _ _ _ _

include hd hW in
theorem joint_limit : Tendsto (L S) atTop (𝓝 (limUnder atTop (L S))) := by
  rw [← joint_log U ht hw h v D e W a σ ρ s]
  exact row_limit U ht hw hd h v _ _ ((P).assignment_full A)

include hd hW in
theorem equation_limit : Tendsto (L T) atTop (𝓝 (limUnder atTop (L T))) := by
  rw [← equation_log U ht hw h v D e W a σ η s]
  exact row_limit U ht hw hd h v _ _ ((P).assignment_full A).equations

theorem original_tests :
    (P).original A = q*d*limUnder atTop (L S) - p*d*limUnder atTop (L T) := by
  have hq := Fintype.card_congr ((a.rowIndex d).trans (ρ.prodCongr (Equiv.refl _)))
  have hp := Fintype.card_congr ((a.eqIndex d).trans (η.prodCongr (Equiv.refl _)))
  change (Fintype.card (a.slots d ⊕ Fin d):ℝ) *
      limUnder atTop (U.hubLog ht hw (Placement.plane h) v (Raw.rows D₀ ((A).rows * B))) -
    Fintype.card (a.slots d) * limUnder atTop (U.hubLog ht hw (Placement.plane h) v
      (Raw.rows D₀ (Presentation.equations ((A).rows * B)))) = _
  rw [joint_log U ht hw h v D e W a σ ρ s,equation_log U ht hw h v D e W a σ η s,hq,hp]
  simp

end Formula

end
end ZilberPink.Spectrum.Presentation
