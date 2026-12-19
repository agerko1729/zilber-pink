import ZilberPink.IntegralGeneric
import ZilberPink.ACNPrincipal

/-!
# A principal isometry normalizing a Hodge group lies in it

The powers of the isometry move a detector inside the finite
set of integral balanced vectors of the given self-pairing.
Hence the vector is periodic. Principal congruence fixes it.
-/

namespace ZilberPink.Coordinates

noncomputable section

open PrincipalLevel
variable {r : ℕ}

open Set Tensor

variable {G : Set (Mat r)} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {B : Mat r} {e : RationalChange r} {n : ℕ}

theorem RationalGroup.finite_detector_powers (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) (hi : e.integral)
    (hq : ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (he : MapsTo e.act G G) (D : LineDetector G) :
    (range (fun j : ℕ => D.vector (e^j))).Finite := by
  have hp (j : ℕ) : (e^j).integral ∧
      (∀ v u, pairing Q ((e^j).l.mulVec v) ((e^j).l.mulVec u) = pairing Q v u) ∧
      MapsTo (e^j).act G G := by
    induction j with
    | zero =>
      rw [pow_zero]
      exact ⟨hG.integralPoints.one_mem.1,by simp,fun T h => by
        change 1 * T * 1 ∈ G
        simpa using h⟩
    | succ j ih =>
      rw [pow_succ]
      refine ⟨RationalChange.integral_comp ih.1 hi,?_,fun T h => ?_⟩
      · intro v u
        rw [RationalChange.mul_l,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,ih.2.1,hq]
      · change ((e^j).comp e).act T ∈ G
        rw [RationalChange.comp_act]
        exact ih.2.2 (he h)
  obtain ⟨F,hF⟩ := finite_balanced_near_frame hB.mem_polarizedFrames D.m D.k (pair D.m D.k Q D.v D.v).re
  refine F.finite_toSet.subset ?_
  rintro _ ⟨j,rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := hp j
  have hc : D.vector (e^j) ∈ copies Q Q D.v := ⟨e^j,h₁,h₂,rfl⟩
  have hb := (D.containment_iff (e^j) h₁ hG hB.basis hT hB).mp
    (fun _ ht => h₃ (pointGroup_le w a B hG hT ht))
  exact hF.self_of_nhds B hB (fun _ => rfl) _ (D.integral_vector _ h₁) hb
    (congrArg Complex.re (pair_of_copy hc)).le

theorem Tensor.LineDetector.fixed_of_finite_powers (D : LineDetector G)
    (h : (range (fun j : ℕ => D.vector (e^j))).Finite) (hn : n = 3 ∨ n = 4) (he : e.Principal n) :
    (rho D.m D.k e.l).mulVec D.v = D.v := by
  have hi : ¬ Function.Injective (fun j : ℕ => D.vector (e^j)) :=
    fun hh => infinite_range_of_injective hh h
  obtain ⟨i,j,heq,hij⟩ := Function.not_injective_iff.mp hi
  have aux (i j : ℕ) (hl : i < j) (hv : D.vector (e^i) = D.vector (e^j)) :
      (rho D.m D.k e.l).mulVec D.v = D.v := by
    refine he.fixed_tensor hn (Nat.sub_pos_of_lt hl) ?_
    calc
      _ = (rho D.m D.k (e^(j-i)).l).mulVec ((rho D.m D.k (e^i).l).mulVec (D.vector (e^i))) := by
        rw [D.recover]
      _ = (rho D.m D.k (e^j).l).mulVec (D.vector (e^j)) := by
        rw [Matrix.mulVec_mulVec,← rho_mul,← RationalChange.mul_l,← pow_add,Nat.sub_add_cancel hl.le,hv]
      _ = _ := D.recover _
  rcases lt_or_gt_of_ne hij with hl | hl
  · exact aux i j hl heq
  · exact aux j i hl heq.symm

theorem RationalGroup.mem_of_principal (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) (hi : e.integral)
    (hq : ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (he : MapsTo e.act G G) (hn : n = 3 ∨ n = 4) (hl : e.Principal n) : e.l ∈ G := by
  obtain ⟨D⟩ := exists_lineDetector hG
  have hv := D.fixed_of_finite_powers (hG.finite_detector_powers hB hT hi hq he D) hn hl
  exact (D.detects _).mpr ⟨e.det_left_ne_zero,1,one_ne_zero,hv.trans (one_smul _ _).symm⟩

end

end ZilberPink.Coordinates
