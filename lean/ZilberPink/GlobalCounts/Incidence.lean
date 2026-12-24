import ZilberPink.GlobalCounts.Offsets
import ZilberPink.CuspEquationsCompact
import ZilberPink.CollisionBranch
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Removing poles in the filtration equations

Conjugation transports parabolic preservation between translated frames.
Multiply by a common denominator for each nilpotent exponential. The
resulting equations test exactly the desired incidence off the pole
divisors and include all points on those divisors.
-/

namespace ZilberPink.Coordinates.GradeProjection

open Matrix Set Filter ComplexGerms HodgeMinors
open HodgeMinors.Relative (analytic_mul)
open HorizontalDimension.JointGraph (PolynomialMatrix)
open scoped Topology Matrix.Norms.Elementwise
open private step_mul_image from ZilberPink.ClosureFlagBound
noncomputable section

section Conjugation
variable {r : ℕ} {a : Fin r → ℤ} {C D F : Mat r} {M : Mat (r * r)}

private def preserving (a : Fin r → ℤ) (F : Mat r) : Submodule ℂ (Mat (r * r)) where
  carrier := {P | Preserves P a F}
  zero_mem' := by
    intro X _
    change EndHodge.unpackEquiv r ((0 : Mat (r * r)).mulVec _) ∈ _
    rw [zero_mulVec, map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro P Q hp hq X hx
    change EndHodge.unpackEquiv r ((P + Q).mulVec _) ∈ _
    rw [add_mulVec, map_add]
    exact (parabolicSpace a F).add_mem (hp X hx) (hq X hx)
  smul_mem' := by
    intro c P hp X hx
    change EndHodge.unpackEquiv r ((c • P).mulVec _) ∈ _
    rw [smul_mulVec, map_smul]
    exact (parabolicSpace a F).smul_mem c (hp X hx)

theorem preserves_smul_iff {c : ℂ} (hc : c ≠ 0) : Preserves (c • M) a F ↔ Preserves M a F :=
  (preserving a F).smul_mem_iff hc

private theorem action_mul (P Q : Mat (r * r)) (X : Mat r) :
    action (P * Q) X = action P (action Q X) := by
  change EndHodge.unpack ((P * Q).mulVec (EndHodge.pack X)) =
    EndHodge.unpack (P.mulVec (EndHodge.pack (EndHodge.unpack (Q.mulVec (EndHodge.pack X)))))
  rw [EndHodge.pack_unpack, mulVec_mulVec]

private theorem action_in_frame {X : Mat r} (h : D * C = 1) (hx : X ∈ parabolicSpace a F) :
    action (EndHodge.action C) X ∈ parabolicSpace a (C * F) := by
  change EndHodge.unpack ((EndHodge.pair C C⁻¹).mulVec (EndHodge.pack X)) ∈ _
  rw [EndHodge.unpack_mulVec, EndHodge.unpack_pack, inv_eq_left_inv h]
  intro p v hv
  rw [step_mul_image] at hv ⊢
  obtain ⟨w, hw, rfl⟩ := hv
  exact ⟨_, hx p w hw, by rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, h, mul_one]⟩

theorem Preserves.conjugate (hp : Preserves M a F) (h : D * C = 1) :
    Preserves (EndHodge.action C * M * EndHodge.action D) a (C * F) := by
  intro X hx
  rw [action_mul, action_mul]
  apply action_in_frame h
  apply hp
  have hy := action_in_frame (mul_eq_one_comm.mp h) hx
  rwa [← mul_assoc, h, one_mul] at hy

theorem preserves_conjugate_iff (h : D * C = 1) :
    Preserves (EndHodge.action C * M * EndHodge.action D) a (C * F) ↔ Preserves M a F := by
  refine ⟨fun hp => ?_, fun hp => hp.conjugate h⟩
  have hi : EndHodge.action D * EndHodge.action C = 1 := by
    rw [← EndHodge.action_mul, h, EndHodge.action_one]
  have hy := hp.conjugate (mul_eq_one_comm.mp h)
  rwa [← mul_assoc, ← mul_assoc, hi, one_mul, mul_assoc, hi, mul_one, ← mul_assoc, h, one_mul] at hy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x₀ : E}

theorem analytic_cone (A : ModelObj) (Y : Subvariety A.X) (j : Fin A.n)
    {ψ : E → Vec A.n} (hψ : AnalyticAt ℂ ψ x₀) :
    ∃ W : Set E, ZerosAt W x₀ ∧ ∀ y a, A.M.rep a j ≠ 0 → A.M.chart j a = ψ y →
      (y ∈ W ↔ a ∈ (Y : Set A.X)) := by
  obtain ⟨C, hC, he⟩ := (A.M.closed_iff _).mp Y.isClosed
  refine ⟨ψ ⁻¹' C, (hC.zerosAt _).preimage hψ rfl, fun y a hj ha => ?_⟩
  rw [he, mem_preimage, mem_preimage, A.M.cone_chart hj hC, ha]

private theorem zeros_preserves {f : E → Mat r} {m : E → Mat (r * r)}
    (hf : AnalyticAt ℂ f x₀) (hf₀ : (f x₀).det ≠ 0) (hm : AnalyticAt ℂ m x₀) :
    ZerosAt {x | Preserves (m x) a (f x)} x₀ := by
  let P := preserving a 1
  let e := (Module.finBasis ℂ (Mat (r * r) ⧸ P)).equivFun
  let L := (e.toLinearMap.comp P.mkQ).toContinuousLinearMap
  let T := fun x => EndHodge.action (f x)
  have hT : AnalyticAt ℂ T x₀ := (EndHodge.analytic_action_at hf₀).comp hf
  have hi : AnalyticAt ℂ (fun x => (T x)⁻¹) x₀ :=
    (analytic_inv_frame_at (show (T x₀).det ≠ 0 from EndHodge.action_det_ne hf₀)).comp hT
  have hz : ZerosAt {x | L ((T x)⁻¹ * m x * T x) = 0} x₀ :=
    ZerosAt.finiteDimensional ((L.analyticAt _).comp (analytic_mul (analytic_mul hi hm) hT))
  apply hz.congr
  have hb : ContinuousAt (fun x => (f x).det) x₀ :=
    continuous_id.matrix_det.continuousAt.comp hf.continuousAt
  filter_upwards [hb.eventually_ne hf₀] with x hx
  change e (P.mkQ ((T x)⁻¹ * m x * T x)) = 0 ↔ _
  rw [e.map_eq_zero_iff, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hu := isUnit_iff_ne_zero.mpr hx
  have h := preserves_conjugate_iff (a := a) (F := f x) (M := m x) ((f x).mul_nonsing_inv hu)
  rwa [EndHodge.action_inv hx, (f x).nonsing_inv_mul hu] at h

/-- Use one common exponent for all entries, so clearing the pole
changes the matrix only by a nonzero scalar on the punctured locus. -/
private theorem clear_pole {k : ℕ} {G : ℂ → Mat k} (h : PolynomialMatrix G)
    {u : E → ℂ} (hu : AnalyticAt ℂ u x₀) :
    ∃ T : E → Mat k, AnalyticAt ℂ T x₀ ∧
      ∀ x, u x ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ T x = c • G (u x)⁻¹ := by
  choose p hp using h
  let m := Finset.univ.sup fun ij : Fin k × Fin k => (p ij.1 ij.2).natDegree
  let T : E → Mat k := fun x i j => ((p i j).reflect m).eval (u x)
  refine ⟨T, analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j =>
    hu.aeval_polynomial _, fun x hx => ⟨u x ^ m, pow_ne_zero _ hx, ?_⟩⟩
  ext i j
  have hdeg : (p i j).natDegree ≤ m :=
    Finset.le_sup (f := fun ij : Fin k × Fin k => (p ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))
  letI := invertibleOfNonzero (inv_ne_zero hx)
  have hv := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) (u x)⁻¹ m (p i j) hdeg
  simp only [invOf_eq_inv, inv_inv, Polynomial.eval₂_id, inv_pow, ← div_eq_mul_inv, hp] at hv
  exact ((div_eq_iff (pow_ne_zero m hx)).mp hv).trans (mul_comm _ _)

end Conjugation

/-! ## Commuting nilpotent logarithms -/

variable {r k : ℕ} {a : Fin r → ℤ} {N : Fin k → Mat r} {F : Mat r} {M : Mat (r * r)}

theorem Preserves.joint {z z' : Vec k} (h : Preserves M a (JointCusp.action N z' * F))
    (hcom : ∀ i j, Commute (N i) (N j)) :
    Preserves (EndHodge.action (JointCusp.action N (z-z')) * M * EndHodge.action (JointCusp.action N (z'-z)))
      a (JointCusp.action N z * F) := by
  have he : JointCusp.action N (z'-z) * JointCusp.action N (z-z') = 1 := by
    rw [← JointCusp.action_add hcom, sub_add_sub_cancel, sub_self, JointCusp.action_zero]
  have hp := h.conjugate he
  rwa [← mul_assoc, ← JointCusp.action_add hcom, sub_add_cancel] at hp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x₀ : E} {u : E → Vec k}

private theorem clear_actions (hcom : ∀ i j, Commute (N i) (N j))
    (hn : ∀ i, IsNilpotent (N i)) (hu : AnalyticAt ℂ u x₀) :
    ∃ T : E → Mat (r * r), AnalyticAt ℂ T x₀ ∧ ∀ x, (∀ i, u x i ≠ 0) →
      ∃ c : ℂ, c ≠ 0 ∧ T x = c • EndHodge.action (JointCusp.action N (fun i => (u x i)⁻¹)) := by
  have h (S : Finset (Fin k)) :
      ∃ T : E → Mat (r * r), AnalyticAt ℂ T x₀ ∧ ∀ x, (∀ i, u x i ≠ 0) →
        ∃ c : ℂ, c ≠ 0 ∧ T x = c • EndHodge.action (NormedSpace.exp (∑ i ∈ S, (u x i)⁻¹ • N i)) := by
    induction S using Finset.induction with
    | empty => exact ⟨fun _ => 1, analyticAt_const, fun _ _ => ⟨1, one_ne_zero, by simp⟩⟩
    | insert i S hi ih =>
      have hp := PolynomialMatrix.phase (hn i)
      obtain ⟨A, hA, he⟩ := clear_pole (hp.action hp.neg_arg (phase_neg_mul (N i))) (analyticAt_pi_iff.mp hu i)
      obtain ⟨B, hB, hf⟩ := ih
      refine ⟨_, analytic_mul hA hB, fun x hx => ?_⟩
      obtain ⟨b, hb, hb'⟩ := he x (hx i)
      obtain ⟨c, hc, hc'⟩ := hf x hx
      refine ⟨b * c, mul_ne_zero hb hc, ?_⟩
      rw [JointCusp.action_insert hcom hi (fun j => (u x j)⁻¹), EndHodge.action_mul]
      change A x * B x = _
      rw [hb', hc', smul_mul_assoc, mul_smul_comm, smul_smul]
  exact h Finset.univ

/-- Include all pole divisors. Off them, the analytic equations test
preservation in the simultaneously translated filtration. -/
theorem many_log_zeros (a : Fin r → ℤ) {f : E → Mat r} {m : E → Mat (r * r)}
    (hcom : ∀ i j, Commute (N i) (N j)) (hn : ∀ i, IsNilpotent (N i))
    (hf : AnalyticAt ℂ f x₀) (hf₀ : (f x₀).det ≠ 0) (hu : AnalyticAt ℂ u x₀)
    (hm : AnalyticAt ℂ m x₀) :
    ZerosAt {x | (∀ i, u x i ≠ 0) → Preserves (m x) a
      (JointCusp.action N (fun i => (u x i)⁻¹ / turn) * f x)} x₀ := by
  let v := fun x => turn • u x
  have hv : AnalyticAt ℂ v x₀ := (analyticAt_const : AnalyticAt ℂ (fun _ : E => turn) x₀).fun_smul hu
  obtain ⟨T, hT, ht⟩ := clear_actions hcom hn hv
  obtain ⟨R, hR, hr⟩ := clear_actions hcom hn hv.neg
  have hz := zeros_preserves (a := a) hf hf₀ (analytic_mul (analytic_mul hR hm) hT)
  have hp : AnalyticAt ℂ (fun x => ∏ i, u x i) x₀ :=
    Finset.analyticAt_fun_prod _ fun i _ => analyticAt_pi_iff.mp hu i
  apply ((ZerosAt.zero hp).union hz).congr
  refine Eventually.of_forall fun x => ?_
  change (∏ i, u x i = 0) ∨ Preserves (R x * m x * T x) a (f x) ↔ _
  by_cases hx : ∀ i, u x i ≠ 0
  swap
  · have he : ∏ i, u x i = 0 := not_ne_iff.mp (fun h => hx (fun i => Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)))
    simp [he, hx]
  have he : ∏ i, u x i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hx i
  have hx' (i) : v x i ≠ 0 := mul_ne_zero turn_ne (hx i)
  let z : Vec k := fun i => (u x i)⁻¹ / turn
  obtain ⟨b, hb, hb'⟩ := ht x hx'
  obtain ⟨c, hc, hc'⟩ := hr x (fun i => neg_ne_zero.mpr (hx' i))
  have hd : (fun i => (v x i)⁻¹) = z := funext fun i => by
    simp only [v, z, Pi.smul_apply, smul_eq_mul, _root_.mul_inv_rev, div_eq_mul_inv]
  rw [hd] at hb'
  rw [show (fun i => ((-v) x i)⁻¹) = -z from funext fun i => by
    simp only [Pi.neg_apply, inv_neg, ← hd]] at hc'
  have h₁ : JointCusp.action N (-z) * JointCusp.action N z = 1 := by
    rw [← JointCusp.action_add hcom, neg_add_cancel, JointCusp.action_zero]
  have h₂ := preserves_conjugate_iff (a := a) (F := JointCusp.action N z * f x)
    (M := m x) (mul_eq_one_comm.mp h₁)
  rw [← mul_assoc, h₁, one_mul] at h₂
  simpa only [mem_setOf_eq, he, iff_true_intro hx, false_or, true_implies, hb', hc', smul_mul_assoc,
    mul_smul_comm, preserves_smul_iff hb, preserves_smul_iff hc] using h₂

end
end ZilberPink.Coordinates.GradeProjection
