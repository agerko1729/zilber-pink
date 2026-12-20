import ZilberPink.PeriodSectionJetsSystem
import ZilberPink.PeriodSectionJetsAtlas

/-!
# Reading the section jets in flat coordinates

The derivative is taken in the local flat patch of the
node. A constant matrix can then be applied to both
parts of the jet.
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates PlaneFlag PlaneVariation Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P S : Finset ℂ} {f : ℂ → X} {V : Variation M r} {hf : Curve M P f}

def betti (S : Finset ℂ) (V : Variation M r) (f : ℂ → X) (T F : ℂ → Mat r) : Index S r → ℂ :=
  fun i => (T i.1.val * (if i.2.1 then deriv (V.localBasis f F i.1.val) i.1.val
    else F i.1.val)) i.2.2.1 i.2.2.2

theorem first_betti (F : Global V hf) (Q : PolMat r) {z : ℂ} (hz : z ∉ P) :
    HasDerivAt (V.localBasis f (fun t => F.F t * evaluate Q t) z)
      (F.F z * first F.connection Q z) z := by
  have h := inverse_derivative (F.equation_self hz) (F.C_det ⟨hz,V.covers _⟩)
  have hi := isUnit_iff_ne_zero.mpr (F.basis z)
  have hd := (h.fun_mul (hasDerivAt_evaluate Q z))
  have he : V.localBasis f (fun t => F.F t * evaluate Q t) z =ᶠ[𝓝 z]
      fun t => (F.C (f z) t)⁻¹ * evaluate Q t := by
    filter_upwards [hf.near hz (V.openPatch _ _ (V.covers (f z)))] with t ht
    simp only [Variation.localBasis,Global.C,Variation.nativeBasis,Matrix.mul_inv_rev,
      nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (V.patchMatrix_det ht)),
      nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.basis t)),mul_assoc]
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  simp only [F.C_self,nonsing_inv_nonsing_inv _ hi,first,mul_sub,neg_mul,mul_assoc,
    nonsing_inv_mul_cancel_left _ _ hi]
  abel

theorem betti_eq_record (F : Global V hf) (ho : ∀ z ∈ S, z ∉ P)
    (Q : PolMat r) (T : ℂ → Mat r) :
    betti S V f T (fun t => F.F t * evaluate Q t) =
      record S F.connection (fun t => T t * F.F t) Q := by
  funext ⟨z,k,i,j⟩
  have hd : deriv (V.localBasis f (fun t => F.F t * evaluate Q t) z.val) z.val =
      F.F z.val * first F.connection Q z.val := (first_betti F Q (ho _ z.property)).deriv
  change (T z.val * (if k then _ else _)) i j =
    (T z.val * F.F z.val * (if k then first F.connection Q z.val else evaluate Q z.val)) i j
  cases k <;> simp only [Bool.false_eq_true,↓reduceIte,hd,mul_assoc]

def bettiSpace (V : Variation M r) (hf : Curve M P f) (S : Finset ℂ) (a : Fin r → ℤ)
    (T : ℂ → Mat r) : Submodule ℂ (Index S r → ℂ) :=
  Submodule.span ℂ (betti S V f T '' {F | (V.planeAtlas hf).Twisted a F})

theorem bettiSpace_eq (D : (V.planeAtlas hf).Splitting) (ho : ∀ z ∈ S, z ∉ P) (T : ℂ → Mat r) :
    bettiSpace V hf S D.degree T =
      space S D.degree (Global.connection D.frame) (fun t => T t * D.frame.F t) := by
  have he : betti S V f T '' {F | (V.planeAtlas hf).Twisted D.degree F} =
      (space S D.degree (Global.connection D.frame) (fun t => T t * D.frame.F t) : Set _) := by
    ext v
    constructor
    · rintro ⟨F,hF,rfl⟩
      obtain ⟨Q,hQ,rfl⟩ := D.polynomial_of_twisted hF
      exact ⟨Q,hQ,(betti_eq_record D.frame ho Q T).symm⟩
    rintro ⟨Q,hQ,rfl⟩
    exact ⟨_,D.twisted_of_polynomial hQ,betti_eq_record D.frame ho Q T⟩
  rw [bettiSpace,he,Submodule.span_eq]

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
