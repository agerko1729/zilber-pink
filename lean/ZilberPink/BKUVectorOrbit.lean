import ZilberPink.BKUVectorVisibility
import ZilberPink.BKUVectorPolynomial
import ZilberPink.BKUVectorTest
import ZilberPink.ACCRowDefs

/-!
# Uniform detection from the orbit row lattice

The qualitative comparison required here only involves the
fixed vectors in one tensor format. Equality of equations
in the degree of the action is sufficient for that comparison.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

open DyadicOrbit.MatrixRows DyadicOrbit.ShortRows
noncomputable section

variable {r m k : ℕ} {Γ : Type} [Group Γ] {τ : Γ →* Operator r} {G : Set (Mat r)}

def FixedAgree (G : Set (Mat r)) (S : Set (Operator r)) (m k : ℕ) : Prop :=
  ∀ v : Word r m k → ℤ, Fixes G v ↔
    ∀ T ∈ S, (tensorOver m k T).mulVec (integralLift v ℤ_[2]) = integralLift v ℤ_[2]

theorem FixedAgree.of_equations (h : EquationsAgree τ (m*k) G) :
    FixedAgree G (Set.range τ) m k := by
  intro v
  have eq (i : Word r m k) := h (Poly.decode ℤ r (m*k) (displacement v i))
  simp only [eval_displacement,tensorOver_complex,sub_eq_zero] at eq
  constructor
  · rintro hv _ ⟨g,rfl⟩
    exact funext fun i => (eq i).mpr (fun T hT => congrFun (hv T hT) i) g
  · intro hv T hT
    exact funext fun i => (eq i).mp (fun g => congrFun (hv _ (Set.mem_range_self g)) i) T hT

theorem detection_of_index (r m k : ℕ) :
    ∃ C : ℕ, ∀ {Γ : Type} [Group Γ] {τ : Γ →* Operator r} {G : Set (Mat r)} {H : ℕ},
      BoundedIndexAndBasis τ (m*k) H → FixedAgree G (Set.range τ) m k →
        DetectsWithLoss G (Set.range τ) m k (C+2*Nat.clog 2 H) := by
  obtain ⟨C,hC⟩ := displacement_bound r m k
  refine ⟨C,?_⟩
  intro Γ _ τ G H hb he h v hv
  refine ⟨fun hf T hT => FixedMod.of_eq _ ((he v).mp hf T hT),fun hf => (he v).mpr ?_⟩
  rintro _ ⟨g,rfl⟩
  funext i
  apply sub_eq_zero.mp
  change (tensorOver m k (τ g)).mulVec (integralLift v ℤ_[2]) i - (v i:ℤ_[2]) = 0
  rw [← eval_displacement]
  have hv' (j) : (v j).natAbs ≤ 2^h := by
    have ht := (hv j).le
    rw [← Int.natCast_natAbs] at ht
    exact_mod_cast ht
  have hh : H ≤ 2^Nat.clog 2 H := Nat.le_pow_clog (by decide) H
  have ht : H*H*height (displacement v i) < 2^(h+(C+2*Nat.clog 2 H)) := by
    calc
      _ ≤ (2^Nat.clog 2 H)*(2^Nat.clog 2 H)*(C*2^h) :=
        Nat.mul_le_mul (Nat.mul_le_mul hh hh) (hC v _ hv' i)
      _ < (2^Nat.clog 2 H)*(2^Nat.clog 2 H)*(2^C*2^h) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)) (by positivity)
      _ = _ := by rw [two_mul,pow_add,pow_add,pow_add]; ring
  refine hb.equation_of_mod ht (fun g' => ?_) g
  rw [eval_displacement]
  exact hf _ (Set.mem_range_self g') i

theorem DetectsWithLoss.mono {S : Set (Operator r)} {a b : ℕ}
    (h : DetectsWithLoss G S m k a) (hab : a ≤ b) : DetectsWithLoss G S m k b := by
  intro d v hv
  exact ⟨fun hf _ hT => h.fixedMod hf hT,
    fun he => (h d v hv).mpr (fun T hT => (he T hT).mono (Nat.add_le_add_left hab _))⟩

end
end ZilberPink.Coordinates.Tensor.BKUDetector
