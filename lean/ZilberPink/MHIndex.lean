import ZilberPink.MOMatrixGroup
import ZilberPink.RealLieArc

/-!
# Lie algebras and finite relative index

A fixed positive power sends the subgroup into the
indicated rational group. This inclusion extends to the
complex algebraic closure. Exponential curves admit roots
of every positive order inside the closure.
-/

namespace ZilberPink.Coordinates

open Set

variable {r : ℕ} {G H : Set (Mat r)}

theorem RationalGroup.lie_subset_of_pow (hG : RationalGroup G) (hH : RationalGroup H) {n : ℕ}
    (hn : n ≠ 0) (h : ∀ A ∈ H, A ^ n ∈ G) : lie H ⊆ lie G := by
  intro X hX
  have hm (t : ℝ) : expFlow X t ∈ G := by
    have hp := h _ (hH.expFlow_mem hX (t / (n : ℝ)))
    have he : n • ((t / (n : ℝ)) • X) = t • X := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
    simpa only [expFlow, ← Matrix.exp_nsmul, he] using hp
  have hh := hG.real_deriv_mem_lie (expFlow_zero X) (Filter.Eventually.of_forall hm) (expFlow_analytic X)
  have he : (fun i j => deriv (fun u => expFlow X u i j) 0) = X :=
    Matrix.ext fun i j => (expFlow_deriv X i j).deriv
  rwa [he] at hh

theorem FrameRegular.matrix_pow (n : ℕ) (i j : Fin r) : FrameRegular (fun A : Mat r => (A ^ n) i j) := by
  induction n generalizing j with
  | zero => simpa only [pow_zero] using (FrameRegular.const (r := r) ((1 : Mat r) i j))
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    exact FrameRegular.sum Finset.univ fun k => (ih k).mul (FrameRegular.entry k j)

theorem RationalChange.pow_l (e : RationalChange r) (n : ℕ) : (e ^ n).l = e.l ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, mul_l, ih]

variable {Γ Δ : Subgroup (RationalChange r)}

/-- Only the intersection needs to have its matrices in the group. -/
theorem lie_matrixClosure_subset (hG : RationalGroup G) (hi : Δ.relIndex Γ ≠ 0)
    (h : ∀ e ∈ Δ ⊓ Γ, e.l ∈ G) : lie (matrixClosure Γ) ⊆ lie G := by
  let n := (Δ.relIndex Γ).factorial
  refine hG.lie_subset_of_pow (rational_matrixClosure Γ) (n := n) (Nat.factorial_ne_zero _) ?_
  apply hG.mapsTo_frameClosure (FrameRegular.matrix_pow n)
  · rintro _ ⟨e, _, rfl⟩
    exact e.det_left_ne_zero
  · intro A hA
    rw [Matrix.det_pow]
    exact pow_ne_zero _ hA.1
  · rintro _ ⟨e, he, rfl⟩
    have hp : e ^ n ∈ Δ ⊓ Γ :=
      Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd hi he (fun m hm hle => Nat.dvd_factorial hm hle)
    simpa only [RationalChange.pow_l] using h _ hp

theorem lie_matrixClosure_eq (hle : Δ ≤ Γ) (hi : Δ.relIndex Γ ≠ 0) :
    lie (matrixClosure Δ) = lie (matrixClosure Γ) := by
  refine Subset.antisymm ?_ (lie_matrixClosure_subset (rational_matrixClosure Δ) hi
    (fun e he => mem_matrixClosure Δ he.1))
  exact lieSpace_mono (rational_matrixClosure Δ) (rational_matrixClosure Γ)
    (matrixClosure_le Δ (rational_matrixClosure Γ) (fun e he => mem_matrixClosure Γ (hle he)))

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem lie_algebraicMonodromy_le (V : Variation M r) (hs : M.Smooth) (z : X) :
    lieSpace (V.rational_algebraicMonodromy z) ≤ lieSpace (V.rational_genericGroup hs z) :=
  lie_matrixClosure_subset (V.rational_genericGroup hs z) (V.integralGenericGroup_relIndex_monodromy hs z)
    (fun _ he => he.1.2)

end Variation
end ZilberPink.Coordinates
