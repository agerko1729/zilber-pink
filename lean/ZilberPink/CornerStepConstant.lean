import ZilberPink.CornerStepSymmetry
import ZilberPink.MovingTestSemicontinuity

/-!
# Upper semicontinuity and reflected jumps force local constancy

At each pair of opposite weights the possible losses in
intersection dimensions have opposite signs.
-/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Filter Matrix Module Set
open scoped Topology
noncomputable section

variable {r : ℕ} {N L : Mat r} (D : Chains N) {a : Fin r → ℤ}

structure Reflected (a : Fin r → ℤ) (L : Mat r) : Prop where
  det : L.det ≠ 0
  jump : ∀ (p : ℤ) (m : ℕ), D.jump (stepSpace a L p) m = D.jump (stepSpace a L (p-m)) (-(m:ℤ))

theorem Reflected.dim (h : D.Reflected a L) (p : ℤ) (m : ℕ) :
    D.stepDim a L p m - D.stepDim a L p (m-1) =
      D.stepDim a L (p-m) (-(m:ℤ)) - D.stepDim a L (p-m) (-(m:ℤ)-1) := h.jump p m

theorem Reflected.local_eq (h : D.Reflected a L) (p k : ℤ) :
    ∀ᶠ T in 𝓝 L, D.Reflected a T → D.stepDim a T p k = D.stepDim a L p k := by
  obtain ⟨u,hu⟩ := (finite_range D.grade).bddAbove
  obtain ⟨l,hl⟩ := (finite_range D.grade).bddBelow
  let B := (max (max u (-l)) (max k (-k))).toNat
  have hU : D.level B = ⊤ := by
    refine top_unique fun x _ => (D.mem_level ..).mpr fun s hs => ?_
    have := hu (mem_range_self s)
    unfold B at hs
    omega
  have hL : D.level (-(B:ℤ)-1) = ⊥ := by
    refine bot_unique fun x hx => D.coord_ext fun s => ?_
    have := hl (mem_range_self s)
    rw [map_zero,(D.mem_level ..).mp hx s (by unfold B;omega)]
  let P (k p : ℤ) := ∀ᶠ T in 𝓝 L, D.Reflected a T → D.stepDim a T p k = D.stepDim a L p k
  have he (n : ℕ) : ∀ m : ℕ, m+n = B → (∀ p, P m p) ∧ (∀ p, P (-(m:ℤ)-1) p) := by
    induction n with
    | zero =>
      intro m hm
      have : m = B := by omega
      subst m
      constructor
      · exact fun p => Eventually.of_forall fun T hT => by
          unfold stepDim
          rw [hU,inf_top_eq,inf_top_eq,finrank_step_eq a p hT.det h.det]
      exact fun p => Eventually.of_forall fun T _ => by unfold stepDim;rw [hL,inf_bot_eq,inf_bot_eq]
    | succ n ih =>
      intro m hm
      obtain ⟨hs,ht⟩ := ih (m+1) (by omega)
      have hg (p) : ∀ᶠ T in 𝓝 L, D.Reflected a T →
          D.stepDim a T p m = D.stepDim a L p m ∧
          D.stepDim a T (p-(m+1:ℕ)) (-(m:ℤ)-1) = D.stepDim a L (p-(m+1:ℕ)) (-(m:ℤ)-1) := by
        filter_upwards [hs p,ht (p-(m+1:ℕ)),D.stepDim_upper a h.det p m,
          D.stepDim_upper a h.det (p-(m+1:ℕ)) (-(m:ℤ)-1)] with T hs ht hs' ht' hT
        have ha := hT.dim D p (m+1)
        have hb := h.dim D p (m+1)
        rw [hs hT,ht hT] at ha
        rw [show (↑(m+1):ℤ)-1 = m by omega,show -(↑(m+1):ℤ) = -(m:ℤ)-1 by omega] at ha hb
        omega
      refine ⟨fun p => (hg p).mono fun T ht h => (ht h).1,fun p => ?_⟩
      filter_upwards [hg (p+(m+1:ℕ))] with T ht h
      simpa only [add_sub_cancel_right] using (ht h).2
  by_cases hk : 0 ≤ k
  · have ha : k.toNat ≤ B := by unfold B;omega
    have hh := (he (B-k.toNat) k.toNat (by omega)).1 p
    rwa [show (k.toNat:ℤ) = k by omega] at hh
  let m := (-k-1).toNat
  have ha : m ≤ B := by unfold B m;omega
  have hh := (he (B-m) m (by omega)).2 p
  rwa [show -(m:ℤ)-1 = k by unfold m;omega] at hh

end
end ZilberPink.Coordinates.WeightEstimate.Chains
