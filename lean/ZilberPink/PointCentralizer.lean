import ZilberPink.FlagStabilizer
import ZilberPink.CopyOrbit
import ZilberPink.PolarizationSum
import ZilberPink.SplitTorus

/-!
# Stabilizers and point groups

A rational isometry fixes a polarized flag exactly when it
centralizes the rational point group of the splitting.
-/

namespace ZilberPink.Coordinates

open Set

variable {r : ℕ} {G : Set (Mat r)}

theorem RationalChange.act_eq_self_iff_commute (e : RationalChange r) (T : Mat r) :
    e.act T = T ↔ Commute T e.l := by
  change e.l * T * e.v = T ↔ T * e.l = e.l * T
  constructor
  · intro h
    calc
      T * e.l = (e.l * T * e.v) * e.l := congrArg (· * e.l) h.symm
      _ = e.l * T := by rw [mul_assoc, e.vl, mul_one]
  · intro h
    rw [← h, mul_assoc, e.lv, mul_one]

theorem RationalGroup.centralizer (hG : RationalGroup G) (H : Set (RationalChange r)) :
    RationalGroup {T ∈ G | ∀ e ∈ H, Commute T e.l} := by
  constructor
  · obtain ⟨E, hE⟩ := hG.equations
    choose P hP using fun e : RationalChange r => e.pull_equations
    let F (e : RationalChange r) (ij : Fin r × Fin r) := P e ij - MvPolynomial.X ij
    refine ⟨E ∪ ⋃ e ∈ H, range (F e), ?_⟩
    ext T
    let L := MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij : Fin r × Fin r => T ij.1 ij.2)
    have he (e : RationalChange r) (ij) : L (F e ij) = (e.act T) ij.1 ij.2 - T ij.1 ij.2 := by
      simp [L, F]
      exact hP e T ij
    rw [hE]
    constructor
    · rintro ⟨⟨hd, hT⟩, hc⟩
      refine ⟨hd, fun p hp => ?_⟩
      rcases hp with hp | hp
      · exact hT p hp
      obtain ⟨e, hm, ij, rfl⟩ := mem_iUnion₂.mp hp
      change L (F e ij) = 0
      rw [he, (e.act_eq_self_iff_commute T).mpr (hc e hm), sub_self]
    · rintro ⟨hd, hT⟩
      refine ⟨⟨hd, fun p hp => hT p (Or.inl hp)⟩, fun e hm => (e.act_eq_self_iff_commute T).mp ?_⟩
      ext i j
      have h : L (F e (i,j)) = 0 := hT _ (Or.inr (mem_iUnion₂.mpr ⟨e, hm, mem_range_self _⟩))
      exact sub_eq_zero.mp ((he e (i,j)).symm.trans h)
  · exact ⟨hG.one_mem, fun e _ => Commute.one_left e.l⟩
  · intro T hT S hS
    exact ⟨hG.mul_mem _ hT.1 _ hS.1, fun e he => (hT.2 e he).mul_left (hS.2 e he)⟩
  · intro T hT
    obtain ⟨S, hS, hl, hr⟩ := hG.inverse_mem _ hT.1
    refine ⟨S, ⟨hS, fun e he => ?_⟩, hl, hr⟩
    change S * e.l = e.l * S
    calc
      S * e.l = S * (e.l * (T * S)) := by rw [hl, mul_one]
      _ = S * (T * (e.l * S)) := by rw [← mul_assoc e.l, ← (hT.2 e he).eq, mul_assoc T]
      _ = e.l * S := by rw [← mul_assoc, hr, one_mul]

variable {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem step_eq_of_commute_split (hb : B.det ≠ 0) (e : RationalChange r)
    (hc : Commute (splitOperator w a B 2 1) e.l) :
    ∀ p, step a B p = step a (e.l * B) p := by
  let D := Matrix.diagonal (fun i => (2 : ℂ) ^ a i)
  have hD : splitOperator w a B 2 1 = B * D * B⁻¹ := by simp [splitOperator, D]
  have hu := isUnit_iff_ne_zero.mpr hb
  let X := B⁻¹ * (e.l * B)
  have heq : D * X = X * D := by
    have h := congrArg (fun T => B⁻¹ * T * B) hc.eq
    rw [hD] at h
    simpa only [mul_assoc, B.nonsing_inv_mul_cancel_left _ hu, B.nonsing_inv_mul hu, mul_one, X] using h
  have hzero (i j : Fin r) (hij : a i < a j) : X i j = 0 := by
    have h := congrFun (congrFun heq i) j
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    by_contra hn
    have he : (2 : ℂ) ^ a i = 2 ^ a j := mul_right_cancel₀ hn (h.trans (mul_comm _ _))
    have h' : (2 : ℝ) ^ a i = 2 ^ a j := by
      apply Complex.ofReal_injective
      simpa using he
    exact ((zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)) hij).ne h'
  have hd : (e.l * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero e.det_left_ne_zero hb
  apply (flagMatch_eq_zero _ hb hd).mp
  funext ⟨i, j⟩
  by_cases h : a i < a j
  · have hz := hzero i j h
    unfold X at hz
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at hz
    simpa only [flagMatch, if_pos h, Pi.zero_apply] using (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hb)
  · simp [flagMatch, h]

namespace PolarizedQuotient

theorem mem_flagStabilizer_iff_commute {Γ : Subgroup (RationalChange r)}
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    {C : polarizedFrames w a Q} (hB : Polarized w a Q B) (hf : ∀ p, step a C.val p = step a B p)
    (e : RationalChange r) :
    e ∈ flagStabilizer Γ C ↔ e ∈ Γ ∧ ∀ T ∈ pointGroup w a B, Commute T e.l := by
  change (e ∈ Γ ∧ ∀ p, e.l.mulVec '' step a C.val p = step a C.val p) ↔ _
  simp_rw [hf]
  refine and_congr_right fun he => ?_
  constructor
  · intro h
    have hp : ∀ p, e.l.mulVec '' piece a B p = piece a B p := by
      have hd := hB.of_rational_isometry hB e (hQ e he)
      have hstep (p) : step a (e.l * B) p = step a B p := (columnSpace_mul ..).trans (h p)
      exact fun p => (columnSpace_mul ..).symm.trans (hd.piece_eq_of_step_eq hB hstep p)
    have hG := (rational_GL (r := r)).centralizer {e}
    have ht : hodgeTorus w a B ⊆ {T ∈ {g : Mat r | g.det ≠ 0} | ∀ b ∈ ({e} : Set _), Commute T b.l} := by
      intro T hT
      refine ⟨torus_invertible w a B hB.basis hT, ?_⟩
      intro b hb
      have hb' : b = e := hb
      subst b
      obtain ⟨z, _, hz⟩ := hT
      rw [(torusOperator_iff w a B hB.basis z T).mpr hz]
      exact (e.act_eq_self_iff_commute _).mp (e.act_torusOperator hB.basis hB.basis hp z)
    exact fun T hT => (pointGroup_le _ _ _ hG ht hT).2 e (mem_singleton e)
  · intro h
    have ht := h (splitOperator w a B 2 1)
      (splitTorus_le_pointGroup w a B hB.basis ⟨2, 1, by norm_num, one_ne_zero, rfl⟩)
    exact fun p => (columnSpace_mul ..).symm.trans (step_eq_of_commute_split hB.basis e ht p).symm

end PolarizedQuotient
end ZilberPink.Coordinates
