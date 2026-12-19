import ZilberPink.AAUFiber
import ZilberPink.DefinedOverAlgebraics

/-!
# Rational extensions preserve gap

The equations of a fixed rational graph with algebraic
coefficients are low. A nonzero denominator at each sampled
base point forces uniqueness on the whole prime fiber.
-/

namespace ZilberPink.Precision

open Filter Set Coordinates Separation PrimeChart MvPolynomial Locus
open scoped Topology
noncomputable section

variable {m n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {z : ℕ → Vec m}


theorem Gap.rational_lift {i : Fin n ↪ Fin m} (hx : Gap L u g (fun a => z a ∘ i))
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ k, Moderate L u g (fun a => z a k))
    (A B : Fin m → JetRing n) (ha : ∀ k e, IsAlgebraic ℚ ((A k).coeff e))
    (hb : ∀ k e, IsAlgebraic ℚ ((B k).coeff e))
    (he : ∀ᶠ a in (L : Filter ℕ), ∀ k, eval (z a ∘ i) (A k) ≠ 0 ∧
      eval (z a ∘ i) (A k) * z a k = eval (z a ∘ i) (B k)) : Gap L u g z := by
  obtain ⟨G⟩ := exists_maximalSystem hu.2 z
  obtain ⟨N⟩ := exists_maximalSystem hu.2 (fun a => z a ∘ i)
  let q := fun k => rename i (A k) * X k - rename i (B k)
  have hq (k) : LowHeight L u (fun _ => q k) := by
    obtain ⟨p,hp⟩ := Chow.exists_algebraic_lift (ha k)
    obtain ⟨t,ht⟩ := Chow.exists_algebraic_lift (hb k)
    apply lowHeight_const hu.2
    have h := Chow.algebraic_map (rename i p * X k - rename i t)
    rw [_root_.map_sub,_root_.map_mul,map_rename,map_rename,map_X,hp,ht] at h
    exact h
  have hval (k) (y : Vec m) : eval y (q k) = 0 ↔
      eval (y ∘ i) (A k) * y k = eval (y ∘ i) (B k) := by
    simp only [q,eval_sub,eval_mul,eval_rename,eval_X,sub_eq_zero]
  have hmem (k) : ∀ᶠ a in (L : Filter ℕ), q k ∈ (G.prime a).asIdeal :=
    (G.low_iff hu.2 (hq k)).mpr (he.mono fun a h => (hval k (z a)).mpr (h k).2)
  apply hx.lift_of_dimension hu hm G N
  apply G.dim_le_of_isolated N hu.2
  filter_upwards [eventually_all.mpr hmem,he] with a hh he
  refine .of_forall fun y hy h₀ => funext fun k => ?_
  have h := (hval k y).mp (hy _ (hh k))
  rw [h₀] at h
  exact mul_left_cancel₀ (he k).1 (h.trans (he k).2.symm)

end
end ZilberPink.Precision
