import ZilberPink.CharacterDyadicReduction
import ZilberPink.AAHOrder

/-!
# Finite dyadic monodromy of an integral representation
-/

namespace ZilberPink.LevelReturn

open Function Trace
noncomputable section

variable {W : Type} [Group W] {r : ℕ} (ρ : W →* Matrix (Fin r) (Fin r) ℤ) (m : ℕ)

def matrices : Completion W →* (Matrix (Fin r) (Fin r) (ZMod (2^m)))ˣ :=
  ((PadicInt.toZModPow (p:=2) m).mapMatrix.toMonoidHom.comp (completedMatrices ρ)).toHomUnits

theorem matrices_continuous : Continuous (matrices ρ m) := by
  have h : Continuous (fun a => (matrices ρ m a).val) :=
    continuous_matrix fun i j => (Energy.Characters.continuous_reduction m).comp ((completedMatrices_continuous ρ).matrix_elem i j)
  exact Units.continuous_iff.mpr ⟨h,h.comp continuous_inv⟩

theorem matrices_eta (a : W) : (matrices ρ m (eta W a)).val = (ρ a).map (Int.castRingHom (ZMod (2^m))) := by
  ext i j
  change PadicInt.toZModPow m (completedMatrices ρ (eta W a) i j) = _
  rw [completedMatrices_eta]
  exact map_intCast _ _

theorem matrices_degree : Nat.card (matrices ρ m).range ≤ 2^(m*r^2) := by
  let f : (matrices ρ m).range → Fin r → Fin r → ZMod (2^m) := fun v => v.val.val
  have h := Nat.card_le_card_of_injective f (show Injective f from fun _ _ he => Subtype.ext (Units.ext he))
  rw [show Nat.card (Fin r → Fin r → ZMod (2^m)) = 2^(m*r^2) from ?_] at h
  · exact h
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul,← pow_mul,pow_two]

end
end ZilberPink.LevelReturn
