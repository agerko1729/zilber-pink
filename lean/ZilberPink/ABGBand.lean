import ZilberPink.ABGAction
import ZilberPink.ABGDigits

/-!
# Joint separation on each dyadic band

Bands are normalized by multiplication by the power at
their upper endpoint. A band of width j on the enlarged
lattice is thus its quotient by the multiples of 2^j.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E)

def test (j : ℕ) (g : Γ) : A.Enlargement →+ ZMod (2^j) :=
  (PadicInt.toZModPow j).toAddMonoidHom.comp ((Dual.eval R A.rows) (A.translated g)).toAddMonoidHom

theorem test_eq (j : ℕ) (g : Γ) (x : A.Enlargement) : A.test j g x = PadicInt.toZModPow j (x (A.translated g)) := rfl

theorem test_act (j : ℕ) (g h : Γ) (x : A.Enlargement) :
    A.test j h (A.act g x) = A.test j (h*g) x := by rw [test_eq,test_eq,act_translated]

theorem test_embedding (j : ℕ) (g : Γ) (x : E) :
    A.test j g (A.embedding x) = PadicInt.toZModPow j (A.e (A.ρ g x)) := rfl

theorem test_congr (j : ℕ) (g : Γ) {x y : A.Enlargement} (h : x-y ∈ multiples A.Enlargement j) :
    A.test j g x = A.test j g y := by
  rw [test_eq,test_eq,digit_eq]
  obtain ⟨v,hv⟩ := h
  exact ⟨v (A.translated g),DFunLike.congr_fun hv.symm _⟩

abbrev Band (j : ℕ) := A.Enlargement ⧸ multiples A.Enlargement j

def bandTest (j : ℕ) (g : Γ) : A.Band j → ZMod (2^j) :=
  Quotient.lift (A.test j g) (fun _ _ h => A.test_congr j g ((Submodule.Quotient.eq _).mp (Quotient.sound h)))

namespace Translates

variable {A} (S : A.Translates)
local notation "q" => finrank R E

theorem reduce_test (j : ℕ) (x : A.Enlargement) (i : Fin q) :
    reduce S.basis.dualBasis.equivFun (fun _ => j) x i = A.test j (S.g i) x := by
  change PadicInt.toZModPow _ (S.basis.dualBasis.equivFun x i) = _
  rw [Basis.dualBasis_equivFun,S.eq_row,test_eq]

theorem separates (j : ℕ) (x y : A.Enlargement) :
    (∀ i, A.test j (S.g i) x = A.test j (S.g i) y) ↔ x-y ∈ multiples A.Enlargement j := by
  rw [← reduce_eq_iff S.basis.dualBasis.equivFun,funext_iff]
  simp only [S.reduce_test]

theorem band_bijective (j : ℕ) : Function.Bijective (fun x : A.Band j => fun i => A.bandTest j (S.g i) x) := by
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := (multiples A.Enlargement j).mkQ_surjective x
    obtain ⟨y,rfl⟩ := (multiples A.Enlargement j).mkQ_surjective y
    exact (Submodule.Quotient.eq _).mpr ((S.separates _ _ _).mp (fun i => congrFun h i))
  intro t
  obtain ⟨x,hx⟩ := reduce_surjective S.basis.dualBasis.equivFun (fun _ => j) t
  exact ⟨(multiples A.Enlargement j).mkQ x,funext fun i => (S.reduce_test _ _ _).symm.trans (congrFun hx i)⟩

end Translates
end Action

end
end ZilberPink.DyadicOrbit
