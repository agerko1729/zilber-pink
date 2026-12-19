import ZilberPink.RiemannTowerLabels

/-!
# The kernel cover has exactly as many sheets as the image of the representation
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
open Trace

namespace Model

variable {P : Finset ℂ} {n : ℕ} (M : Model P n) (x : M.Ω)

namespace Tower

variable {M x} (T : Tower M x) {H : Type} [Group H] (ρ : M.fundamental x →* H)

def label (y : T.above) := ρ.rangeRestrict (T.reach_surjective y).choose

variable {ρ} (h : T.Realizes ρ)
include h

theorem label_reach (a : M.fundamental x) : (T.label ρ (T.reach a)).val = ρ a :=
  (T.reach_eq h _ a).mp (T.reach_surjective (T.reach a)).choose_spec

theorem label_bijective : Bijective (T.label ρ) := by
  constructor
  · intro a b he
    obtain ⟨u,rfl⟩ := T.reach_surjective a
    obtain ⟨v,rfl⟩ := T.reach_surjective b
    apply (T.reach_eq h u v).mpr
    rw [← T.label_reach h u,← T.label_reach h v,he]
  rintro ⟨_,a,rfl⟩
  exact ⟨T.reach a,Subtype.ext (T.label_reach h a)⟩

theorem degree : Nat.card T.above = Nat.card ρ.range :=
  Nat.card_congr (Equiv.ofBijective _ (T.label_bijective h))

theorem label_turn (a : M.fundamental x) {v w : T.above}
    (he : T.N.turn _ (M.projection x a) v.val = w.val) :
    (T.label ρ w).val = ρ a * (T.label ρ v).val := by
  obtain ⟨b,rfl⟩ := T.reach_surjective v
  have hw : T.reach (a*b) = w := by
    apply Subtype.ext
    change T.N.turn _ (M.projection x (a*b)) T.u = w.val
    rw [map_mul,map_mul]
    exact he
  rw [← hw,T.label_reach h,T.label_reach h,map_mul]

end Tower

end Model

end
end ZilberPink.RiemannCover
