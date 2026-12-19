import ZilberPink.ABSFlow
import ZilberPink.ABSTwists

/-!
# Boundary criteria for products of nilpotent exponentials

The parameters of the exponentials are unrestricted and may
in particular be branches of logarithms. Only the integral powers
are used in the orbit hypothesis.
-/

namespace ZilberPink.Coordinates

open Set Filter Tensor NormedSpace
open scoped Topology Matrix.Norms.Frobenius

variable {r m k : ℕ}

namespace Tensor

/-- Finite products of exponentials with complex parameters. -/
def exponentialTwists (S : Set (Mat r)) : Submonoid (Mat r) :=
  Submonoid.closure {A | ∃ N ∈ S, ∃ z : ℂ, exp (z • N) = A}

/-- Each indicated operator has finite forward orbit on this vector. -/
def FinitePowerOrbits (S : Set (Mat r)) (v : Word r m k → ℂ) : Prop :=
  ∀ N ∈ S, (range (fun t : ℕ => (rho m k (exp N ^ t)).mulVec v)).Finite

theorem FinitePowerOrbits.fixed {S : Set (Mat r)} {v : Word r m k → ℂ} (h : FinitePowerOrbits S v)
    (hn : ∀ N ∈ S, IsNilpotent N) {T : Mat r} (ht : T ∈ exponentialTwists S) :
    (rho m k T).mulVec v = v := by
  let K : Submonoid (Mat r) :=
    { carrier := {T | (rho m k T).mulVec v = v}
      one_mem' := by simp
      mul_mem' := by
        intro X Y hx hy
        change (rho m k (X * Y)).mulVec v = v
        rw [rho_mul,← Matrix.mulVec_mulVec,show (rho m k Y).mulVec v = v from hy]
        exact hx }
  have he : exponentialTwists S ≤ K := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨N,hN,z,rfl⟩
    exact fixed_exp_of_finite_powers (hn N hN) (h N hN) z
  exact he ht

end Tensor

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {i : X} {v : Word r m k → ℂ} {b : Vec n}

theorem invariantTensorFrameAt_of_nilpotent {Q : Matrix (Fin r) (Fin r) ℚ}
    {F : Vec n → Mat r} {S : Set (Mat r)} {C : ℝ} (hn : ∀ N ∈ S, IsNilpotent N)
    (ha : ∀ s t, AnalyticAt ℂ (fun z => F z s t) b)
    (h : ∀ᶠ z in 𝓝 b, ∀ (x : X) (a : ℂ), a ≠ 0 → z = a • M.rep x →
      (F z).det ≠ 0 ∧ ∃ T ∈ exponentialTwists S, T.det ≠ 0 ∧
        ∃ e ∈ integralFlagTransports V.label (V.Q x) Q (V.H x x) (T * F z),
          ∀ u ∈ copies (V.Q i) Q v, Balanced V.weight V.label (e.l * V.H x x) u →
            FinitePowerOrbits S u ∧ ‖u‖ ≤ C) : V.InvariantTensorFrameAt i v b := by
  refine ⟨Q,F,{u | FinitePowerOrbits S u},C,ha,?_⟩
  filter_upwards [h] with z hz x a ha' he
  obtain ⟨hd,T,ht,hT,e,he',hb⟩ := hz x a ha' he
  exact ⟨hd,T,hT,e,he',fun _ hu => FinitePowerOrbits.fixed hu hn ht,hb⟩

end Variation
end ZilberPink.Coordinates
