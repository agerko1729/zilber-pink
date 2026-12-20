import ZilberPink.HCSimilitude
import ZilberPink.PathFlags

/-!
# Infinitesimal isometries in weight zero

The transported point groups preserve the reference
polarization exactly. Their infinitesimal actions
are skew for the complex bilinear form.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology
noncomputable section

variable {r : ℕ}

def formIsometries (Q : Matrix (Fin r) (Fin r) ℚ) : Set (Mat r) :=
  {g | g.det ≠ 0 ∧ g.transpose * Q.map (algebraMap ℚ ℂ) * g = Q.map (algebraMap ℚ ℂ)}

theorem rational_formIsometries (Q : Matrix (Fin r) (Fin r) ℚ) : RationalGroup (formIsometries Q) := by
  let N := Q.map (algebraMap ℚ ℂ)
  have he (g h : Mat r) : (g*h).transpose * N * (g*h) = h.transpose * (g.transpose * N * g) * h := by
    simp only [Matrix.transpose_mul,mul_assoc]
  constructor
  · let P (i j : Fin r) : MvPolynomial (Fin r × Fin r) ℚ :=
      (∑ b, (∑ a, MvPolynomial.X (a,i) * MvPolynomial.C (Q a b)) * MvPolynomial.X (b,j)) - MvPolynomial.C (Q i j)
    refine ⟨{f | ∃ i j, f = P i j},?_⟩
    ext g
    let e := MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij : Fin r × Fin r => g ij.1 ij.2)
    have hp (i j) : e (P i j) = 0 ↔ (g.transpose * N * g) i j = N i j := by
      simp [e,P,N,Matrix.mul_apply,sub_eq_zero]
    constructor
    · rintro ⟨hg,h⟩
      refine ⟨hg,?_⟩
      rintro _ ⟨i,j,rfl⟩
      exact (hp i j).mpr (congrArg (fun A : Mat r => A i j) h)
    rintro ⟨hg,h⟩
    exact ⟨hg,Matrix.ext fun i j => (hp i j).mp (h _ ⟨i,j,rfl⟩)⟩
  · exact ⟨by simp,by simp⟩
  · rintro g ⟨hg,hg'⟩ h ⟨hh,hh'⟩
    refine ⟨by rw [Matrix.det_mul];exact mul_ne_zero hg hh,?_⟩
    exact (he g h).trans ((congrArg (fun T => h.transpose * T * h) hg').trans hh')
  rintro g ⟨hg,hg'⟩
  obtain ⟨h,hh,hgh,hhg⟩ := rational_GL.inverse_mem g hg
  refine ⟨h,⟨hh,?_⟩,hgh,hhg⟩
  have hv := he g h
  change g.transpose * N * g = N at hg'
  simpa only [hgh,Matrix.transpose_one,mul_one,one_mul,hg'] using hv.symm

theorem Polarized.pointGroup_le_isometries {w : ℤ} {a : Fin r → ℤ} {Q B}
    (h : Polarized w a Q B) (hw : w = 0) : pointGroup w a B ⊆ formIsometries Q := by
  apply pointGroup_le _ _ _ (rational_formIsometries Q)
  intro T hT
  refine ⟨torus_invertible w a B h.basis hT,?_⟩
  obtain ⟨z,hz,he⟩ := hT
  rw [(torusOperator_iff _ _ _ h.basis z T).mpr he,h.torusOperator_pull hz,hw]
  simp

theorem lie_formIsometries {Q : Matrix (Fin r) (Fin r) ℚ} {T : Mat r}
    (hT : T ∈ lie (formIsometries Q)) :
    T.transpose * Q.map (algebraMap ℚ ℂ) = -(Q.map (algebraMap ℚ ℂ) * T) := by
  let N := Q.map (algebraMap ℚ ℂ)
  obtain ⟨f,h₀,he,hf⟩ := hT
  have hd (i j) : HasDerivAt (fun t => f t i j) (T i j) 0 := by
    rw [← (hf i j).2]
    exact (hf i j).1.differentiableAt.hasDerivAt
  have hu (i j : Fin r) : HasDerivAt (fun t => ((f t).transpose * N) i j) ((T.transpose * N) i j) 0 := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact HasDerivAt.fun_sum fun l _ => (hd l i).mul_const (N l j)
  apply eq_neg_of_add_eq_zero_left
  ext i j
  have hv : HasDerivAt (fun t => ((f t).transpose * N * f t) i j)
      ((T.transpose * N * f 0 + (f 0).transpose * N * T) i j) 0 := by
    rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
    change HasDerivAt (fun t => ∑ l, ((f t).transpose * N) i l * f t l j) _ 0
    exact HasDerivAt.fun_sum fun l _ => (hu i l).fun_mul (hd l j)
  have hh : (fun t => ((f t).transpose * N * f t) i j) =ᶠ[𝓝 0] fun _ => N i j :=
    he.mono fun _ ht => congrArg (fun A : Mat r => A i j) ht.2
  simpa only [h₀,Matrix.transpose_one,mul_one,one_mul,Matrix.zero_apply] using
    ((hv.congr_of_eventuallyEq hh.symm).unique (hasDerivAt_const 0 (N i j)))

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X) (hw : V.weight = 0)
include hw

theorem genericGroup_le_isometries : V.genericGroup z ⊆ formIsometries (V.Q z) := by
  rintro T ⟨x,γ,ht⟩
  have he : (V.transportChange γ).act '' V.markedGroup x x =
      pointGroup V.weight V.label (V.transportedFrame γ).val :=
    (V.transportChange γ).pointGroup_eq fun _ => (columnSpace_mul _ _ _).symm
  exact (V.polarized_transportedFrame γ).pointGroup_le_isometries hw (he.subset ht)

theorem genericLie_skew {T : Mat r} (ht : T ∈ lie (V.genericGroup z)) :
    T.transpose * (V.Q z).map (algebraMap ℚ ℂ) = -((V.Q z).map (algebraMap ℚ ℂ) * T) := by
  obtain ⟨f,h₀,he,hf⟩ := ht
  exact lie_formIsometries ⟨f,h₀,he.mono fun _ h => V.genericGroup_le_isometries z hw h,hf⟩

end Variation
end
end ZilberPink.Coordinates
