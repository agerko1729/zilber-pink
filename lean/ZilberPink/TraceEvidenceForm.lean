import ZilberPink.TraceEvidenceAlgebra

/-!
# Flat arithmetic matrix forms on an affine chart

Flatness is tested only on tangent vectors to the arithmetic
Zariski closure. An ambient extension of the matrix entries is used
to take derivatives.
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

variable {d : ℕ} {x : Vec d}

structure Form (d s : ℕ) where
  locus : Set (Vec d)
  C : Vec d → Vec d →L[ℂ] Mat s
  diff : ∀ x ∈ locus, DifferentiableAt ℂ C x
  arith : ∀ x ∈ locus, ∀ k i j, RationalAt (fun y => C y (Pi.basisFun ℂ (Fin d) k) i j) x
  flat : ∀ x ∈ locus, ∀ u ∈ tangent locus x, ∀ v ∈ tangent locus x,
    fderiv ℂ C x u v - fderiv ℂ C x v u = C x u * C x v - C x v * C x u

namespace Form

variable (D : Form d r) (δ : ArithmeticDerivation)

private theorem diff_basis (hx : x ∈ D.locus) (k : Fin d) :
    fderiv ℂ D.C x (δ ∘ x) (Pi.basisFun ℂ (Fin d) k) = δ.mat (D.C x (Pi.basisFun ℂ (Fin d) k)) := by
  let v := Pi.basisFun ℂ (Fin d) k
  have h := (D.diff _ hx).hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℂ) v x)
  ext i j
  have he := (LogDegree.entry i j).hasFDerivAt.comp _ h
  have hh := (D.arith _ hx k i j).derivative δ
  change fderiv ℂ ((LogDegree.entry i j) ∘ fun z => D.C z v) x (δ ∘ x) = _ at hh
  erw [he.fderiv] at hh
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.flip_apply,map_zero,zero_add] at hh
  exact hh

private theorem mat_scale (c : ℂ) (M : Mat r) :
    δ.mat (c • M) = c • δ.mat M + δ c • M := by
  ext i j
  simp only [ArithmeticDerivation.mat,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,δ.leibniz]
  ring

theorem arithmetic_derivative (hx : x ∈ D.locus) (v : Vec d) :
    δ.mat (D.C x v) = fderiv ℂ D.C x (δ ∘ x) v + D.C x (δ ∘ v) := by
  have hv : v ∈ Submodule.span ℂ (Set.range (Pi.basisFun ℂ (Fin d))) := by
    rw [(Pi.basisFun ℂ (Fin d)).span_eq];trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k,rfl⟩ := hv
    have he : δ ∘ (Pi.basisFun ℂ (Fin d) k) = 0 := by
      ext i
      simp only [Function.comp_apply,Pi.basisFun_apply,Pi.single_apply,Pi.zero_apply]
      split_ifs <;> simp
    rw [he,map_zero,add_zero,D.diff_basis δ hx k]
  | zero =>
    have he : δ ∘ (0 : Vec d) = 0 := funext fun _ => map_zero δ
    rw [he,map_zero,map_zero,δ.mat_zero,zero_add]
  | add u v _ _ hu hv =>
    have he : δ ∘ (u+v) = (δ ∘ u) + (δ ∘ v) := funext fun _ => map_add δ _ _
    rw [he,map_add,map_add,map_add,δ.mat_add,hu,hv]
    abel
  | smul c v _ hv =>
    have he : δ ∘ (c • v) = c • (δ ∘ v) + δ c • v := by
      ext j
      simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,δ.leibniz]
      ring
    rw [he,map_add,map_smul,map_smul,map_smul,map_smul,mat_scale,hv,smul_add]
    abel

end Form
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
