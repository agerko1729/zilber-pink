import ZilberPink.FFSaturation
import ZilberPink.FlatFlag
import ZilberPink.PeriodZero
import ZilberPink.LocalLattice

/-!
# The saturated sum of two subsystems

For disjoint subspaces we saturate the sum of the integral
lattices and change coordinates once in all local frames.
On any subvariety where both period ranks vanish, the rank
of the saturated sum vanishes as well.
-/

namespace ZilberPink.Coordinates

open Set Filter HodgeSum
open scoped Topology

variable {r s t : ℕ}

theorem WeightZeroMap.rebase {A B : Matrix (Fin r) (Fin s) ℂ} {a : Fin s → ℤ} {b : Fin r → ℤ}
    {C : Mat s} {D : Mat r} (h : WeightZeroMap A a C b D)
    {J : Mat s} (hJ : J.det ≠ 0) (he : B * J = A) : WeightZeroMap B a (J * C) b D := by
  intro z hz
  have ht : torusOperator 0 a (J * C) z = J * torusOperator 0 a C z * J⁻¹ := by
    simp only [torusOperator, Matrix.mul_inv_rev, mul_assoc]
  rw [ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, h z hz, ← he]
  simp only [Matrix.mul_assoc, J.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hJ), Matrix.mul_one]

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem period_zero_of_flag_germs [IrreducibleSpace X] (V : Variation M r) (Z : Subvariety X)
    (heq : ∀ (i : X) (d : ℕ) (f : Vec d → X), M.Plot f → (∀ᶠ u in 𝓝 0, f u ∈ (Z : Set X)) →
      f 0 ∈ V.patch i → ∀ᶠ u in 𝓝 0, ∀ p, step V.label (V.H i (f u)) p = step V.label (V.H i (f 0)) p) :
    V.data.p Z = 0 := by
  classical
  change (maxRank r (V.periodTest (Z : Set X)) : ℤ) = 0
  suffices maxRank r (V.periodTest (Z : Set X)) = 0 by rw [this, Nat.cast_zero]
  apply Nat.findGreatest_eq_zero_iff.mpr
  rintro k hk _ ⟨i, f, B, hf, hF, hB, hinj⟩
  obtain ⟨hb, hflags⟩ := hB.flags.self_of_nhds
  have hh := heq i k f hf (hF.mono fun _ hu => hu.2) hF.self_of_nhds.1
  have he : ∀ᶠ u in 𝓝 (0 : Vec k), ∀ p, step V.label (B u) p = step V.label (B 0) p := by
    filter_upwards [hh, hB.flags] with u hu h p
    exact (h.2 p).trans ((hu p).trans (hflags p).symm)
  have h := hinj (fun _ => 1) (fun _ => tangent_of_fixed_flag V.label B hB.analytic hb he _ _)
  exact one_ne_zero (congrFun h ⟨0, hk⟩)

namespace Subsystem

variable {V : Variation M r} {E : IntegralEmbedding r s} {F : IntegralEmbedding r t}
    (D : V.Subsystem E) (H : V.Subsystem F) (G : IntegralEmbedding r (s + t))
    (J : Mat (s + t)) (hg : G.space = E.space ⊔ F.space) (hj : J.det ≠ 0) (ha : G.A * J = E.joinColumns F)

noncomputable def join : V.Subsystem G where
  weight := D.weight
  label := Fin.append D.label H.label
  H i x := J * block (D.H i x) (H.H i x)
  basis i x hx := by
    rw [Matrix.det_mul, block_det]
    exact mul_ne_zero hj (mul_ne_zero (D.basis _ _ hx) (H.basis _ _ hx))
  compatible i x hx :=
    (E.compatible_joinColumns F (D.basis _ _ hx) (H.basis _ _ hx)
      (D.compatible i x hx) (H.compatible i x hx)).rebase hj ha
  invariant i j x hi hh := by
    rw [hg]
    intro v hv
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
    rw [Matrix.mulVec_add]
    exact Submodule.mem_sup.mpr ⟨_, D.invariant i j x hi hh hu, _, H.invariant i j x hi hh hw, rfl⟩

variable [IrreducibleSpace X] {Z : Subvariety X}

theorem join_period_zero (hD : D.variation.data.p Z = 0) (hH : H.variation.data.p Z = 0) :
    (D.join H G J hg hj ha).variation.data.p Z = 0 := by
  apply period_zero_of_flag_germs
  intro i d f hf hZ hi
  have hu := D.variation.eventually_step_eq_of_period_zero hD hf hZ (i := i) hi
  have hv := H.variation.eventually_step_eq_of_period_zero hH hf hZ (i := i) hi
  filter_upwards [hu, hv] with u hu hv p
  let b := Fin.append D.label H.label
  let B := fun y => block (D.H i y) (H.H i y)
  have he : step b (B (f u)) p = step b (B (f 0)) p := by
    ext v
    change v ∈ step (Fin.append D.label H.label) (block _ _) p ↔
      v ∈ step (Fin.append D.label H.label) (block _ _) p
    rw [mem_step, mem_step]
    exact and_congr (iff_of_eq (congrArg (left v ∈ ·) (hu p)))
      (iff_of_eq (congrArg (right v ∈ ·) (hv p)))
  have hm (y) : step b (J * B y) p = J.mulVec '' step b (B y) p := columnSpace_mul _ _ _
  change step b (J * B (f u)) p = step b (J * B (f 0)) p
  rw [hm, hm, he]

theorem exists_join (hd : Disjoint E.space F.space) :
    ∃ (A : IntegralEmbedding r (s + t)) (T : V.Subsystem A), A.space = E.space ⊔ F.space ∧
      ∀ Z, D.variation.data.p Z = 0 → H.variation.data.p Z = 0 → T.variation.data.p Z = 0 := by
  obtain ⟨A, R, he, hr, hm⟩ := E.exists_saturated_join F hd
  exact ⟨A, D.join H A R he hr hm, he, fun _ => D.join_period_zero H A R he hr hm⟩

theorem exists_join_period_zero (hd : Disjoint E.space F.space)
    (hD : D.variation.data.p Z = 0) (hH : H.variation.data.p Z = 0) :
    ∃ (A : IntegralEmbedding r (s + t)) (T : V.Subsystem A),
      A.space = E.space ⊔ F.space ∧ T.variation.data.p Z = 0 := by
  obtain ⟨A, T, he, hp⟩ := D.exists_join H hd
  exact ⟨A, T, he, hp Z hD hH⟩

end Subsystem
end Variation
end ZilberPink.Coordinates
