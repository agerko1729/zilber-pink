import ZilberPink.ACWTwist
import ZilberPink.ACWUpper
import ZilberPink.ACWSeparate

/-!
# Opposition on each homogeneous weight

For weight k the spectra of the two gradings on
the common quotient differ by 2k. This excludes
intersection above the line p + q = w + k.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

open HodgeMinors

def view (B N : Mat r) (b : ℂ) (v : Vec r) := B⁻¹.mulVec ((phase N (b*Complex.I)).mulVec v)

theorem view_zero (hB : B.det ≠ 0) (b : ℂ) (u : Vec r) (he : view B N b u = 0) : u = 0 := by
  have h := congrArg (fun v => (phase N (-(b*Complex.I))).mulVec (B.mulVec v)) he
  dsimp only [view] at h
  rwa [mulVec_mulVec _ B,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB),one_mulVec,mulVec_mulVec,
    phase_neg_mul,one_mulVec,mulVec_zero,mulVec_zero] at h

variable (D : Chains N) (h : Relations w a Q B N D.Y)
include h

theorem Relations.view_act (b : ℂ) (hb : b^2 = 1) (t : ℤ) (u : Vec r) (j : ℤ) (i : Fin r) :
    view B N b (act D w a B b t u - (j:ℂ) • u) i =
      ((2*a i-w+t-j:ℤ):ℂ) * view B N b u i := by
  let F := phase N (b*Complex.I)
  have he : B⁻¹ * F * (upperPart w a B N + b • D.Y) =
      diagonal (fun j => ((2*a j-w:ℤ):ℂ)) * (B⁻¹ * F) := by
    rw [mul_assoc,← h.twist D b hb,grade,← mul_assoc,← mul_assoc,← mul_assoc,
      B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h.pol.basis),one_mul,mul_assoc]
  have hh (v : Vec r) : view B N b v = (B⁻¹ * F).mulVec v := mulVec_mulVec ..
  rw [hh,hh,act,mulVec_sub,mulVec_add,mulVec_smul,mulVec_smul,mulVec_mulVec,he,
    ← mulVec_mulVec,Pi.sub_apply,Pi.add_apply,mulVec_diagonal,Pi.smul_apply,Pi.smul_apply]
  simp only [smul_eq_mul,Int.cast_sub,Int.cast_add]
  ring

theorem Relations.separation {u v : Vec r} {p q k : ℤ} (huv : coupled D k u v)
    (hf : (phase N Complex.I).mulVec u ∈ step a B p)
    (hg : (phase N Complex.I).mulVec (star v) ∈ step a B q) (hi : w+k < p+q) :
    SplitLimit.high D (k+1) u := by
  intro s hs
  refine separate (D.B.coord s) (coupled D k) (view B N 1) (view B N (-1))
    (fun i => 2*a i-w+0) (fun i => 2*a i-w+2*k)
    (act D w a B 1 0) (act D w a B (-1) (2*k)) (view_zero h.pol.basis 1)
    (view_zero h.pol.basis (-1)) (fun _ _ hh => eq_coord D hh s (by omega))
    (fun _ _ hh j => h.advance D hh j) (h.view_act D 1 (by norm_num) 0)
    (h.view_act D (-1) (by norm_num) (2*k)) u v huv ?_
  intro i j hu hv
  have h₁ : p ≤ a i := by
    by_contra ht
    apply hu
    simpa only [view,one_mul] using (mem_step_iff a B (isUnit_iff_ne_zero.mpr h.pol.basis) _ _).mp hf i ht
  have h₂ : a j ≤ w-q := by
    by_contra ht
    apply hv
    apply kills_high h.pol (p := w-q) _ j (lt_of_not_ge ht)
    rw [star_phase h.n.1]
    simpa using hg
  change 2*a i-w+0 ≠ 2*a j-w+2*k
  omega

theorem Relations.opposed {v : Vec r} {p q k : ℤ} (hv : D.Y.mulVec v = (k:ℂ) • v)
    (hf : (phase N Complex.I).mulVec v ∈ step a B p)
    (hg : (phase N Complex.I).mulVec (star v) ∈ step a B q) (hi : w+k < p+q) : v = 0 := by
  have he (s : D.Index) (hs : D.grade s ≠ k) : D.B.coord s v = 0 := by
    have hd := congrArg (D.B.coord s) hv
    rw [Chains.Y,D.graded_coord,map_smul,smul_eq_mul] at hd
    by_contra hn
    exact hs (Int.cast_injective (mul_right_cancel₀ hn hd))
  have ht : SplitLimit.high D k v := fun s hs => he s hs.ne
  have hu := h.separation D ⟨ht,ht,fun s _ => by rw [sub_self,map_zero]⟩ hf hg hi
  apply D.B.repr.injective
  ext s
  change D.B.coord s v = D.B.coord s 0
  rw [map_zero]
  by_cases hh : D.grade s = k
  · exact hu s (by omega)
  exact he s hh

end
end ZilberPink.Coordinates.SplitLimit
