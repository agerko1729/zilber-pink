import Mathlib.Analysis.Matrix.Normed
import ZilberPink.FrameClosure
import ZilberPink.MTConnected

/-!
# Regular homomorphisms of rational matrix groups

The matrix entries are regular on GL. Multiplicativity and
compatibility with field automorphisms are required on the
specified source group. The image closure in GL and inverse
images of rational groups within the source are rational.
-/

namespace ZilberPink.Coordinates

open Set Filter MatrixWords
open scoped Topology Matrix.Norms.Elementwise

variable {r s : ℕ}

structure RegularHom (G : Set (Mat r)) (F : Mat r → Mat s) : Prop where
  regular : ∀ i j, FrameRegular (fun A => F A i j)
  one : F 1 = 1
  mul : ∀ A ∈ G, ∀ B ∈ G, F (A * B) = F A * F B
  map : ∀ (σ : ℂ ≃+* ℂ) A, A ∈ G → F (A.map σ) = (F A).map σ

theorem FrameRegular.eval_polynomial {I : Type*} {f : Mat r → I → ℂ}
    (h : ∀ i, FrameRegular (fun A => f A i)) (p : MvPolynomial I ℂ) :
    FrameRegular (fun A => MvPolynomial.eval (f A) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using FrameRegular.const (r := r) c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (h i)

theorem FrameRegular.analyticAt {f : Mat r → ℂ} (h : FrameRegular f) {A : Mat r} (hd : A.det ≠ 0) :
    AnalyticAt ℂ f A := by
  obtain ⟨p, q, h⟩ := h
  have ha : AnalyticAt ℂ (fun (T : Mat r) i j => T i j) A := analyticAt_id
  have he (p : Pol r) : AnalyticAt ℂ (fun T => eval T p) A :=
    AnalyticAt.aeval_mvPolynomial (f := fun (T : Mat r) (ij : Fin r × Fin r) => T ij.1 ij.2)
      (fun ij => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha ij.1) ij.2) p
  apply ((he p).div (he q) (h A hd).1).congr
  filter_upwards [continuous_id.matrix_det.continuousAt.eventually_ne hd] with T hT
  exact (h T hT).2.symm

namespace RegularHom

variable {G : Set (Mat r)} {H : Set (Mat s)} {F : Mat r → Mat s}

theorem analyticAt (h : RegularHom G F) {A : Mat r} (hd : A.det ≠ 0) : AnalyticAt ℂ F A :=
  analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => (h.regular i j).analyticAt hd

theorem det_ne (h : RegularHom G F) (hG : RationalGroup G) {A : Mat r} (hA : A ∈ G) :
    (F A).det ≠ 0 := by
  obtain ⟨B, hB, hAB, _⟩ := hG.inverse_mem A hA
  have he : F A * F B = 1 := by rw [← h.mul A hA B hB, hAB, h.one]
  intro hz
  have hh := congrArg Matrix.det he
  simp only [Matrix.det_mul, Matrix.det_one, hz, zero_mul, zero_ne_one] at hh

private theorem rational_closure {S : Set (Mat r)} (h₁ : 1 ∈ S)
    (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (hs : ∀ (σ : ℂ ≃+* ℂ) A, A ∈ S → A.map σ ∈ S) :
    RationalGroup {T | T.det ≠ 0 ∧ T ∈ affine S} := by
  let K := fun _ : Unit => S
  have he : products K = S := by
    apply Subset.antisymm _ (subset_products K ())
    apply iUnion_subset
    intro l
    induction l with
    | nil => exact singleton_subset_iff.mpr h₁
    | cons i l ih =>
      rintro _ ⟨A, hA, B, hB, rfl⟩
      exact hm A hA B (ih hB)
  have hh : RationalGroup (groupClosure K) := by
    apply rational_groupClosure
    rw [he]
    exact hs
  simpa only [groupClosure, he] using hh

theorem rational_image_closure (h : RegularHom G F) (hG : RationalGroup G) :
    RationalGroup {T | T.det ≠ 0 ∧ T ∈ affine (F '' G)} := by
  apply rational_closure (S := F '' G) ⟨1, hG.one_mem, h.one⟩
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨A * B, hG.mul_mem A hA B hB, h.mul A hA B hB⟩
  rintro σ _ ⟨A, hA, rfl⟩
  exact ⟨A.map σ, hG.map_mem σ hA, h.map σ A hA⟩

theorem rational_preimage (h : RegularHom G F) (hG : RationalGroup G) (hH : RationalGroup H) :
    RationalGroup {T | T ∈ G ∧ F T ∈ H} := by
  let S := {T | T ∈ G ∧ F T ∈ H}
  have he : S = {T | T.det ≠ 0 ∧ T ∈ affine S} := by
    apply Subset.antisymm
    · exact fun T hT => ⟨hG.det_ne hT.1, subset_affine S hT⟩
    rintro T ⟨hd, ha⟩
    have hT := hG.mem_of_affine (affine_mono (show S ⊆ G from fun _ h' => h'.1) ha) hd
    refine ⟨hT, hH.mem_of_affine ?_ (h.det_ne hG hT)⟩
    intro p hp
    have hf : FrameRegular (fun A => eval (F A) p) :=
      FrameRegular.eval_polynomial (fun ij : Fin s × Fin s => h.regular ij.1 ij.2) p
    exact hf.zero_of_mem_closure (S := S) (fun _ hu => hG.det_ne hu.1)
      (fun _ hu => hp _ hu.2) ⟨hd, ha⟩
  change RationalGroup S
  rw [he]
  apply rational_closure (S := S) ⟨hG.one_mem, h.one.symm ▸ hH.one_mem⟩
  · rintro A ⟨hA, hA'⟩ B ⟨hB, hB'⟩
    exact ⟨hG.mul_mem A hA B hB, (h.mul A hA B hB).symm ▸ hH.mul_mem _ hA' _ hB'⟩
  rintro σ A ⟨hA, hA'⟩
  exact ⟨hG.map_mem σ hA, (h.map σ A hA).symm ▸ hH.map_mem σ hA'⟩

end RegularHom
end ZilberPink.Coordinates
