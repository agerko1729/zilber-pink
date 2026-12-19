import ZilberPink.GaloisPacketLogarithm

/-!
# Uniform packet weights throughout a logarithmic range of precisions
-/

namespace ZilberPink.Trace

open Function Set Filter
open scoped Topology
noncomputable section

namespace Markings
open RiemannCover GaloisPacket Module
variable {W F H D T Γ : Type} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype H] [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ)
    {E : SubfieldQ} (p : E.fixingSubgroup →* M.kernel) (x : M.State)

theorem index_le_all (m : ℕ) :
    (M.stabilizer p x m).index ≤ 2 ^ ((Fintype.card H * Fintype.card D ^ 2 + Fintype.card D)*m) := by
  haveI : Subsingleton (ZMod (2^0)) := by rw [pow_zero]; infer_instance
  exact M.index_le p x m (Nat.zero_le m) (fun _ =>
    ⟨fun _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩)

variable [FiniteDimensional ℚ E]

/-- Every substitution is allowed. Packets at two substitutions can
    coincide when the two reduced systems agree. -/
theorem uniform_mass {θ h ε : ℝ} (hθ : 0 < θ)
    (he : 2*((Fintype.card H * Fintype.card D ^ 2 + Fintype.card D : ℕ) : ℝ)*θ < 1)
    (hh : 0 ≤ h) (hε : 0 < ε) (c : ℕ) :
    ∀ᶠ k : ℝ in atTop, ∀ t ≤ width θ k + c, ∀ (K : M.PacketField p x (t+width θ k))
      (L : SubfieldQ) [FiniteDimensional ℚ L] (hL : K.K ≤ L) (g : GalQ),
      (1+h+Real.log k + (t+width θ k : ℕ)) / (mass (packet hL g)*k) < ε := by
  let b := Fintype.card H * Fintype.card D ^ 2 + Fintype.card D
  filter_upwards [fixed_packet_small (finrank ℚ E) c b finrank_pos hθ.le he hh hε] with k hk
  intro t ht K L _ hL g
  rw [K.weight hL]
  refine hk _ t (Nat.pos_of_ne_zero (M.stabilizer p x _).index_ne_zero_of_finite) ?_ ht
  refine (M.index_le_all p x _).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul_left b (by omega)

end Markings

end
end ZilberPink.Trace
