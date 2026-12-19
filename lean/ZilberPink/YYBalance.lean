import ZilberPink.YYGate

/-!
# Balance of the ordinary and transformed upper-digit readings
-/

namespace ZilberPink.Entropy
open Matrix
noncomputable section

variable {Ω Ω' E : Type*} [Fintype Ω] [Fintype Ω']

theorem mass_equiv (L : Ω ≃ Ω') (e : Ω' → E) (a : E) : mass (e ∘ L) a = mass e a := by
  classical
  rw [mass_eq_sum, mass_eq_sum, ← L.sum_comp (fun x => if e x = a then (1 : ℝ) else 0)]
  rfl

def uniformEntropy (e : Ω → E) : ℝ :=
  (∑ x, -Real.log (mass e (e x) / Fintype.card Ω)) / Fintype.card Ω

theorem entropy_of_balance [Nonempty Ω] {e : Ω → E} {N : ℝ}
    (h : ∀ a, mass e a / Fintype.card Ω = N⁻¹) : uniformEntropy e = Real.log N := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp [uniformEntropy, h, hc]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {t s : ℕ}

theorem mass_upperLabels (a : ι → ZMod (2 ^ s)) :
    mass (upperLabels (t := t)) a = ((2 : ℝ) ^ t) ^ Fintype.card ι := by
  let f : (ι → Fin (2 ^ t)) → {x : ι → Label t s // upperLabels x = a} :=
    fun j => ⟨fun i => labelEquiv t s (a i,j i), funext fun i => upper_labelEquiv _ _ _ _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      funext i
      exact congrArg Prod.snd ((labelEquiv t s).injective (congrArg (fun u => u.val i) h))
    · rintro ⟨x,hx⟩
      choose p hp using fun i => (labelEquiv t s).surjective (x i)
      refine ⟨fun i => (p i).2, Subtype.ext (funext fun i => ?_)⟩
      have he : (p i).1 = a i := by
        rw [← upper_labelEquiv t s (p i).1 (p i).2, Prod.mk.eta, hp i]
        exact congrFun hx i
      change labelEquiv t s (a i, (p i).2) = x i
      rw [← he, Prod.mk.eta, hp]
  rw [mass, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]

theorem balance_upperLabels (a : ι → ZMod (2 ^ s)) :
    mass (upperLabels (t := t)) a / Fintype.card (ι → Label t s) =
      (((2 : ℝ)^s)^Fintype.card ι)⁻¹ := by
  rw [mass_upperLabels, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, pow_add, mul_pow]
  field_simp

theorem balance_gate (A : Matrix ι ι (Label t s)) (hA : IsUnit A) (a : ι → ZMod (2 ^ s)) :
    mass (fun x => upperLabels (x ᵥ* A)) a / Fintype.card (ι → Label t s) =
      (((2 : ℝ)^s)^Fintype.card ι)⁻¹ := by
  let L : (ι → Label t s) ≃ (ι → Label t s) := Equiv.ofBijective (fun x => x ᵥ* A)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨vecMul_injective_of_isUnit hA, rfl⟩)
  change mass (upperLabels ∘ L) a / _ = _
  rw [mass_equiv, balance_upperLabels]

theorem upperLabels_entropy (ι : Type*) [Fintype ι] [DecidableEq ι] (t s : ℕ) :
    uniformEntropy (upperLabels (ι := ι) (t := t) (s := s)) =
      (Fintype.card ι : ℝ) * s * Real.log 2 := by
  rw [entropy_of_balance balance_upperLabels, Real.log_pow, Real.log_pow, mul_assoc]

theorem transformed_entropy (A : Matrix ι ι (Label t s)) (hA : IsUnit A) :
    uniformEntropy (fun x => upperLabels (x ᵥ* A)) = (Fintype.card ι : ℝ) * s * Real.log 2 := by
  rw [entropy_of_balance (balance_gate A hA), Real.log_pow, Real.log_pow, mul_assoc]

end
end ZilberPink.Entropy
