import ZilberPink.TensorSpan
import ZilberPink.TensorTransport
import ZilberPink.TensorCut
import ZilberPink.TensorPolynomial

/-!
# Detection by a complex flag orbit (§9.2)

Let G be a rational algebraic group containing the first Hodge torus.
If the flag of the second polarized structure is in the complex
G-orbit of the first flag, its torus lies in G. In each padded tensor
power we split the span of G by centered Hodge weights. The orbit
transporter respects the upper filtration and its complex conjugate
respects the lower one. Both belong to G. Polynomial separation then
recovers membership in G without an assumption on Hodge loci.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ} {G : Set (Mat r)} {w : ℤ} {a : Fin r → ℤ}
  {B D T : Mat r} {Q Q' : Matrix (Fin r) (Fin r) ℚ}

namespace Tensor

theorem mem_of_hulls (hG : RationalGroup G) (ht : T.det ≠ 0)
    (hm : ∀ m, act m T ∈ hull m G) : T ∈ G := by
  obtain ⟨E, he⟩ := hG.equations
  rw [he]
  refine ⟨ht, fun p hp => ?_⟩
  obtain ⟨m, L, hL⟩ := exists_linear_eval p
  have hk : hull m G ≤ L.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨X, hx, rfl⟩
    change L (act m X) = 0
    rw [hL]
    rw [he] at hx
    exact hx.2 p hp
  rw [← hL]
  exact hk (hm m)

theorem stable_at_source (m : ℕ) (hG : RationalGroup G) (hB : B.det ≠ 0)
    (hT : hodgeTorus w a B ⊆ G) :
    ∀ p X, X ∈ framed m G B → low w a p X ∈ framed m G B := by
  apply (low_mem_iff w a _).mpr
  intro t ht hs X hx
  have he := invariant m G hG (hT (torusOperator_mem w a B hB ht)) hx
  change act m (torusOperator w a B t) * (act m B * X) ∈ hull m G at he
  have hb : act m B⁻¹ * act m B = 1 := by
    rw [← act_mul, B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB), act_one]
  rw [act_torusOperator m w a B ht hs] at he
  simp only [mul_assoc] at he
  rw [← mul_assoc (act m B⁻¹), hb, one_mul] at he
  exact he

theorem stable_at_target (m : ℕ) (hG : RationalGroup G)
    (hB : Polarized w a Q B) (hD : Polarized w a Q' D)
    (hT : hodgeTorus w a B ⊆ G) (hg : T ∈ G)
    (hf : ∀ p, T.mulVec '' step a B p = step a D p) :
    ∀ p X, X ∈ framed m G D → low w a p X ∈ framed m G D := by
  intro p
  have hg' := hG.conj_mem hg
  exact transfer_cut (fun i => label w a i < p) (framed m G B) (framed m G D)
    (act m (D⁻¹ * T * B)) (act m (D⁻¹ * T.map (starRingEnd ℂ) * B)) (act m (B⁻¹ * 1 * D))
    (transport_injective m hB.basis hD.basis (hG.det_ne hg))
    (transport_injective m hB.basis hD.basis (hG.det_ne hg'))
    (transport_injective m hD.basis hB.basis (hG.det_ne hG.one_mem))
    (move m G hG hD.basis hg) (move m G hG hD.basis hg') (move m G hG hB.basis hG.one_mem)
    (fun i j hi hj => act_transport_zero m hD hf (lt_of_lt_of_le hi (le_of_not_gt hj)))
    (fun i j hi hj => act_conj_transport_zero m hB hD hf (lt_of_lt_of_le hj (le_of_not_gt hi)))
    (stable_at_source m hG hB.basis hT p)

theorem circle_mem (hG : RationalGroup G)
    (hB : Polarized w a Q B) (hD : Polarized w a Q' D)
    (hT : hodgeTorus w a B ⊆ G) (hg : T ∈ G)
    (hf : ∀ p, T.mulVec '' step a B p = step a D p)
    (t : ℂ) (ht : t ≠ 0) (hs : star t = t⁻¹) : torusOperator w a D t ∈ G := by
  refine mem_of_hulls hG
    (torus_invertible w a D hD.basis (torusOperator_mem w a D hD.basis ht)) ?_
  intro m
  have hx : act m D⁻¹ ∈ framed m G D := by
    change act m D * act m D⁻¹ ∈ hull m G
    rw [← act_mul, D.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hD.basis)]
    exact act_mem m G hG.one_mem
  rw [act_torusOperator m w a D ht hs, mul_assoc]
  exact (low_mem_iff w a _).mp (stable_at_target m hG hB hD hT hg hf) t ht hs _ hx

end Tensor

/-- Transport of flags alone suffices. The transporting matrix in G
may be complex and need not respect the pure splitting. -/
theorem pointGroup_le_of_flag_orbit (hG : RationalGroup G)
    (hB : Polarized w a Q B) (hD : Polarized w a Q' D)
    (hT : hodgeTorus w a B ⊆ G) (hg : T ∈ G)
    (hf : ∀ p, T.mulVec '' step a B p = step a D p) : pointGroup w a D ⊆ G :=
  pointGroup_le w a D hG (torus_le_of_circle w a hB.basis hD.basis hG hT
    (Tensor.circle_mem hG hB hD hT hg hf))

end ZilberPink.Coordinates
