import ZilberPink.BKUVectorFlow
import ZilberPink.BKUVectorStabilizer

/-!
# Detecting an infinitesimal obstruction by integral local points

The loss is the bit length of the integral Lie generators
plus a format constant. The group need not be connected.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

open DyadicOrbit DyadicOrbit.ShortRows DyadicOrbit.MatrixRows PadicLie
noncomputable section

theorem lie_of_fixedMod (r m k : ℕ) :
    ∃ C : ℕ, ∀ {G : Set (Mat r)} (hG : RationalGroup G) (a b : ℕ), LieBound hG (2^b) →
      ∀ (u : Word r m k → ℤ), (∀ i, |u i| ≤ (2:ℤ)^a) →
        (∀ T ∈ operators hG, FixedMod T (a+b+C) u) →
          lieSpace hG ≤ lieSpace (rational_stabilizer u) := by
  obtain ⟨c,hc⟩ := displacement_bound r m k
  let d := m*k
  let q := Poly.width r d
  let D := Action.derivativeScale q
  let F := height (Poly.initial r d)*Poly.velocityBound r d
  let C := D*F*c
  refine ⟨C,?_⟩
  rintro G hG a b ⟨l,X,hs,hx⟩ u hu hf
  have hu' (j) : (u j).natAbs ≤ 2^a := by
    have ht := hu j
    rw [← Int.natCast_natAbs] at ht
    exact_mod_cast ht
  rw [← hs,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have hi : (X i).map (Int.castRingHom ℂ) ∈ lieSpace hG :=
    hs ▸ Submodule.subset_span (Set.mem_range_self i)
  refine lie_stabilizer_of_deriv u fun s => ?_
  let z := displacement u s
  have hd : 2^(a+b+C) ∣ D*(rowRate (X i) z).natAbs :=
    dvd_rowRate hG (X i) hi z (fun T hT => by rw [eval_displacement]; exact hf _ hT s)
  have ht : D*(rowRate (X i) z).natAbs < 2^(a+b+C) := by
    calc
      _ ≤ D*(F * 2^b * height z) := Nat.mul_le_mul_left _ (rowRate_bound _ (hx i) _)
      _ ≤ D*(F * 2^b * (c*2^a)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hc _ _ hu' s))
      _ = 2^(a+b)*C := by rw [pow_add]; unfold C; ring
      _ < 2^(a+b)*2^C := mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
      _ = _ := (pow_add ..).symm
  have hz : rowRate (X i) z = 0 := by
    by_contra bad
    have hm : 0 < D := Nat.pos_of_ne_zero (Action.derivativeScale_ne _)
    exact ht.not_ge (Nat.le_of_dvd (Nat.mul_pos hm (Int.natAbs_pos.mpr bad)) hd)
  have hh := rowRate_deriv (X i) z
  rw [hz,Int.cast_zero] at hh
  simpa only [z,eval_displacement,tensorOver_complex] using hh

variable {r m k : ℕ}

theorem operators_stabilize (v : Word r m k → ℤ) {T : Operator r}
    (hT : T ∈ operators (rational_stabilizer v)) :
    (tensorOver m k T).mulVec (integralLift v ℤ_[2]) = integralLift v ℤ_[2] := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  let H := group (rational_stabilizer v) 2
  have he : EquationsAgree (representation H) (m*k) (Set.range (embedded H f)) :=
    agree_range _ _ _
  exact (FixedAgree.of_equations he v).mp (fun A hA => (range_subset (rational_stabilizer v) le_rfl f hA).2) T hT

end
end ZilberPink.Coordinates.Tensor.BKUDetector
