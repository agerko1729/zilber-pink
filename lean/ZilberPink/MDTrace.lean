import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import ZilberPink.MDGram
import ZilberPink.MHIndex
import ZilberPink.EADerived

/-!
# Vanishing trace on invariant subspaces

A determinant with finite image is locally constant at the
identity on the algebraic closure of the subgroup. Its
infinitesimal character is the trace.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r s : ℕ}

private theorem analytic_det_one : AnalyticAt ℂ (fun T : Mat r => T.det) 1 :=
  (FrameRegular.det (A := fun T : Mat r => T) FrameRegular.entry).analyticAt (by simp)

theorem fderiv_det_one (X : Mat r) : fderiv ℂ (fun T : Mat r => T.det) 1 X = X.trace := by
  let D := 1 + (Polynomial.X : Polynomial ℂ) • X.map Polynomial.C
  let g := fun z : ℂ => (1 : Mat r) + z • X
  have hd : HasDerivAt g X 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℂ)).smul_const X).const_add (1 : Mat r)
  have he : (fun T : Mat r => T.det) ∘ g = fun z => D.det.eval z := by
    funext z
    let e := Polynomial.evalRingHom z
    have hh : D.map e = g z := by
      ext i j
      change e (D i j) = g z i j
      simp [D, g, e, Matrix.one_apply, apply_ite]
      exact mul_comm _ _
    exact ((e.map_det D).trans (congrArg Matrix.det hh)).symm
  have hf := analytic_det_one.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp [g])
  rw [he] at hf
  exact (hf.unique (D.det.hasDerivAt 0)).trans (Matrix.derivative_det_one_add_X_smul X)

namespace ComplexEmbedding

variable (E : ComplexEmbedding r s) {X : Mat r} {G : Set (Mat r)}

theorem trace_of_finite_det (Γ : Subgroup (RationalChange r))
    (h : (range fun e : Γ => (E.l e.val.l).det).Finite) (hx : X ∈ lie (matrixClosure Γ)) :
    (E.l X).trace = 0 := by
  classical
  let F := fun A : Mat r => (E.l A).det
  let K := h.toFinset
  have hr : FrameRegular F := by
    obtain ⟨p, hp⟩ := E.exists_det_polynomial
    exact ⟨p, 1, fun A _ => by simp [F, hp]⟩
  have hm (T : Mat r) (ht : T ∈ matrixClosure Γ) : F T ∈ K := by
    have hp : FrameRegular (fun A => ∏ b ∈ K, (F A - b)) := by
      simp_rw [sub_eq_add_neg]
      exact FrameRegular.prod K fun b => hr.add (FrameRegular.const (-b))
    have hd : ∀ A ∈ RationalChange.l '' (Γ : Set (RationalChange r)), A.det ≠ 0 := by
      rintro _ ⟨e, _, rfl⟩
      exact e.det_left_ne_zero
    have hz : ∏ b ∈ K, (F T - b) = 0 := by
      apply hp.zero_of_mem_closure hd _ ht
      rintro _ ⟨e, he, rfl⟩
      exact Finset.prod_eq_zero (h.mem_toFinset.mpr ⟨⟨e, he⟩, rfl⟩) (sub_self _)
    obtain ⟨b, hb, he⟩ := Finset.prod_eq_zero_iff.mp hz
    rwa [sub_eq_zero.mp he]
  obtain ⟨f, h₀, hf, hd⟩ := hx
  have hf' : HasDerivAt f X 0 := by
    change HasDerivAt (fun z i j => f z i j) (fun i j => X i j) 0
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    rw [← (hd i j).2]
    exact (hd i j).1.differentiableAt.hasDerivAt
  have hl : HasDerivAt (E.l ∘ f) (E.l X) 0 := E.l.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hf'
  have hh : HasDerivAt (F ∘ f) (E.l X).trace 0 := by
    rw [← fderiv_det_one]
    exact analytic_det_one.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp [h₀])
  let b := F (f 0)
  have hn : ∀ᶠ v in 𝓝 b, v ∉ K.erase b :=
    (K.erase b).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  have he : F ∘ f =ᶠ[𝓝 0] fun _ => b := by
    filter_upwards [hf, hh.continuousAt.eventually hn] with t ht hv
    by_contra hne
    exact hv (Finset.mem_erase.mpr ⟨hne, hm _ ht⟩)
  rw [← hh.deriv, he.deriv_eq, deriv_const]

theorem trace_of_derived (he : ∀ T ∈ G, E.Preserves T) (hx : X ∈ derivedSpan G) :
    (E.l X).trace = 0 := by
  induction hx using Submodule.span_induction with
  | mem T h =>
    obtain ⟨A, ha, B, hb, rfl⟩ := h
    rw [map_sub, Matrix.trace_sub, E.l_mul _ (E.preserves_lie he hb), E.l_mul _ (E.preserves_lie he ha),
      Matrix.trace_mul_comm, sub_self]
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, Matrix.trace_add, ha, hb, zero_add]
  | smul _ _ _ ha => rw [map_smul, Matrix.trace_smul, ha, smul_zero]

end ComplexEmbedding
end ZilberPink.Coordinates
