import ZilberPink.BKUVectorAlternative
import ZilberPink.ACNVector

/-!
# Testing one short tensor at two precisions

Operators need only separate a candidate from each fixed tensor.
They need not form a group or fix the entire space.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

open Matrix
noncomputable section

abbrev Operator (r : ℕ) := Matrix (Fin r) (Fin r) ℤ_[2]

variable {r m k : ℕ} {G : Set (Mat r)} {S : Set (Operator r)}

def FixedMod (T : Operator r) (L : ℕ) (v : Word r m k → ℤ) : Prop :=
  ∀ i, (2:ℤ_[2])^L ∣ (tensorOver m k T).mulVec (integralLift v ℤ_[2]) i - (v i:ℤ_[2])

theorem FixedMod.of_eq {T : Operator r} {v : Word r m k → ℤ} (L : ℕ)
    (h : (tensorOver m k T).mulVec (integralLift v ℤ_[2]) = integralLift v ℤ_[2]) :
    FixedMod T L v := by
  intro i
  rw [h,integralLift,sub_self]
  exact dvd_zero _

theorem FixedMod.mono {T : Operator r} {L K : ℕ} {v : Word r m k → ℤ}
    (h : FixedMod T L v) (hk : K ≤ L) : FixedMod T K v :=
  fun i => (pow_dvd_pow _ hk).trans (h i)

theorem FixedMod.of_congruent {T : Operator r} {L : ℕ} {u v : Word r m k → ℤ}
    (h : FixedMod T L v) (he : Congruent L u v) : FixedMod T L u := by
  choose z hz using he
  have eq : integralLift u ℤ_[2] = integralLift v ℤ_[2] + (2:ℤ_[2])^L • integralLift z ℤ_[2] := by
    funext i
    change (u i:ℤ_[2]) = (v i:ℤ_[2]) + (2:ℤ_[2])^L*(z i:ℤ_[2])
    rw [sub_eq_iff_eq_add'.mp (hz i),Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  intro i
  obtain ⟨c,hc⟩ := h i
  refine ⟨c + (tensorOver m k T).mulVec (integralLift z ℤ_[2]) i - (z i:ℤ_[2]),?_⟩
  change _ - integralLift u ℤ_[2] i = _
  rw [eq,mulVec_add,mulVec_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,integralLift]
  linear_combination hc

/-- The separating operator may depend on both vectors. -/
def Visible (G : Set (Mat r)) (S : Set (Operator r)) (m k L : ℕ) : Prop :=
  ∀ u v : Word r m k → ℤ, (∀ i, |u i| < (2:ℤ)^(width r m k*L)) → ¬ Fixes G u →
    Fixes G v → ∃ T ∈ S, FixedMod T ((width r m k+1)*L) v ∧ ¬ FixedMod T ((width r m k+1)*L) u

theorem Visible.lifting {L : ℕ} (h : Visible G S m k L) : VectorLifting G m k L := by
  intro u v hu hv he
  by_contra bad
  obtain ⟨_,_,hf,hn⟩ := h u v hu bad hv
  exact hn (hf.of_congruent he)

theorem Visible.short {L : ℕ} (h : Visible G S m k L) (hL : 0 < L) :
    Short G m k ((2:ℝ)^(width r m k * L)) := h.lifting.short hL

/-- An additive precision loss, uniform over the size and choice of the vector. -/
def DetectsWithLoss (G : Set (Mat r)) (S : Set (Operator r)) (m k b : ℕ) : Prop :=
  ∀ (h : ℕ) (v : Word r m k → ℤ), (∀ i, |v i| < (2:ℤ)^h) →
    (Fixes G v ↔ ∀ T ∈ S, FixedMod T (h+b) v)

theorem DetectsWithLoss.fixedMod {L b : ℕ} (h : DetectsWithLoss G S m k b)
    {v : Word r m k → ℤ} (hv : Fixes G v) {T : Operator r} (hT : T ∈ S) : FixedMod T L v := by
  let a := Finset.univ.sup (fun i => (v i).natAbs) + L
  have ha (i) : |v i| < (2:ℤ)^a := by
    rw [← Int.natCast_natAbs]
    have he : (v i).natAbs ≤ a :=
      (Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i)).trans (Nat.le_add_right _ _)
    exact_mod_cast he.trans_lt Nat.lt_two_pow_self
  exact ((h a v ha).mp hv T hT).mono (by unfold a; omega)

theorem DetectsWithLoss.visible {b L : ℕ} (h : DetectsWithLoss G S m k b) (hb : b ≤ L) :
    Visible G S m k L := by
  intro u v hu hn hv
  have ht : ¬ ∀ T ∈ S, FixedMod T (width r m k*L+b) u := mt (h _ u hu).mpr hn
  push Not at ht
  obtain ⟨T,hT,hf⟩ := ht
  exact ⟨T,hT,h.fixedMod hv hT,fun he => hf (he.mono (by rw [add_mul,one_mul]; omega))⟩

end
end ZilberPink.Coordinates.Tensor.BKUDetector
