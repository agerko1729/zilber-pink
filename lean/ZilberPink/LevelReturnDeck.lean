import ZilberPink.LevelReturnCover

/-!
# Right deck action of the full finite monodromy image
-/

namespace ZilberPink.RiemannCover.Model.Tower

open Set Function Trace
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {x : M.Ω}
    (L : Tower M x) {H : Type} [Group H] {ρ : M.fundamental x →* H} (h : L.Realizes ρ)

private theorem exists_deck (h : L.Realizes ρ) (y : L.above) :
    ∃ B : Arrow L.N L.N, B.layer L.u = y.val := by
  apply Arrow.exists_of_loop_le
  intro w hw
  rw [← L.N.turn_eta] at hw ⊢
  obtain ⟨a,ha,he⟩ := (L.fixed_iff ρ h _).mp hw
  obtain ⟨b,rfl⟩ := L.reach_surjective y
  have hd : L.reach (a*b) = L.reach b := (L.reach_eq h _ _).mpr (by rw [map_mul,ha,one_mul])
  have hc := congrArg Subtype.val hd
  change L.N.turn _ (M.projection x (a*b)) L.u = _ at hc
  rw [map_mul,map_mul,he] at hc
  exact hc

def markLabel : ρ.range ≃ L.above := (Equiv.ofBijective _ (L.label_bijective h)).symm

def deck (g : ρ.range) : Arrow L.N L.N := (L.exists_deck h (L.markLabel h g)).choose

theorem at_deck (g : ρ.range) : (L.deck h g).layer L.u = (L.markLabel h g).val :=
  (L.exists_deck h (L.markLabel h g)).choose_spec

theorem deck_proj (g : ρ.range) (z : L.N.Ω) : L.A.map ((L.deck h g).map z) = L.A.map z := by
  let F := L.A.map ∘ (L.deck h g).map
  have he : M.π ∘ F = M.π ∘ L.A.map :=
    funext fun y => ((L.A.proj _).trans ((L.deck h g).proj y)).trans (L.A.proj y).symm
  have ht : F L.u.val = L.A.map L.u.val := by
    apply congrArg Subtype.val (show L.A.layer ((L.deck h g).layer L.u) = L.A.layer L.u from ?_)
    rw [L.at_deck,L.atMark]
    exact (L.markLabel h g).property
  exact congrFun (M.S.cover.eq_of_comp_eq (L.A.continuous.comp (L.deck h g).continuous) L.A.continuous he _ ht) z

theorem mark_reach (a : M.fundamental x) : L.markLabel h (ρ.rangeRestrict a) = L.reach a := by
  apply (L.markLabel h).symm.injective
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext (L.label_reach h a).symm

theorem deck_mark (g k : ρ.range) : (L.deck h g).layer (L.markLabel h k).val = (L.markLabel h (k*g)).val := by
  obtain ⟨a,rfl⟩ := ρ.rangeRestrict_surjective k
  obtain ⟨b,rfl⟩ := ρ.rangeRestrict_surjective g
  rw [← map_mul,L.mark_reach,L.mark_reach]
  change (L.deck h _).layer (L.N.turn _ (M.projection x a) L.u) = L.N.turn _ (M.projection x (a*b)) L.u
  rw [Arrow.natural,L.at_deck,L.mark_reach,map_mul,map_mul]
  rfl

theorem deck_one (z : L.N.Ω) : (L.deck h 1).map z = z := by
  have hu := L.at_deck h 1
  rw [← map_one ρ.rangeRestrict,L.mark_reach,L.reach_one,map_one] at hu
  exact congrFun (L.cover.eq_of_comp_eq (L.deck h 1).continuous continuous_id (funext (L.deck_proj h 1))
    L.u.val (congrArg Subtype.val hu)) z

theorem deck_mul (g k : ρ.range) (z : L.N.Ω) : (L.deck h g).map ((L.deck h k).map z) = (L.deck h (k*g)).map z := by
  have hu : (L.deck h g).layer ((L.deck h k).layer L.u) = (L.deck h (k*g)).layer L.u := by rw [L.at_deck,L.deck_mark,L.at_deck]
  exact congrFun (L.cover.eq_of_comp_eq ((L.deck h g).continuous.comp (L.deck h k).continuous) (L.deck h (k*g)).continuous
    (funext fun _ => ((L.deck_proj h g _).trans (L.deck_proj h k _)).trans (L.deck_proj h (k*g) _).symm)
    L.u.val (congrArg Subtype.val hu)) z

theorem deck_injective (z : L.N.Ω) : Injective (fun g => (L.deck h g).map z) := by
  intro g k he
  have ht := L.cover.eq_of_comp_eq (L.deck h g).continuous (L.deck h k).continuous
    (funext fun _ => (L.deck_proj h g _).trans (L.deck_proj h k _).symm) z he
  apply (L.markLabel h).injective
  apply Subtype.ext
  rw [← L.at_deck,← L.at_deck]
  exact Subtype.ext (congrFun ht L.u.val)

def deckFiber [PathConnectedSpace M.Ω] [Finite H] (z : L.N.Ω) :
    ρ.range ≃ ↥(L.A.map ⁻¹' {L.A.map z}) := by
  let f : ρ.range → ↥(L.A.map ⁻¹' {L.A.map z}) := fun g => ⟨(L.deck h g).map z,L.deck_proj h g z⟩
  let e := L.fiberLabel h (L.A.map z)
  have hi : Injective f := fun g k he => L.deck_injective h z (congrArg Subtype.val he)
  have hs := Finite.surjective_of_injective (e.injective.comp hi)
  exact Equiv.ofBijective f ⟨hi,fun z => by obtain ⟨g,hg⟩ := hs (e z); exact ⟨g,e.injective hg⟩⟩

end
end ZilberPink.RiemannCover.Model.Tower
