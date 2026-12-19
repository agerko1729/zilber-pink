import ZilberPink.GateUniformSplit

/-!
# Common product coordinates for two independent finite readings
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


variable {Ω E Y : Type} [Fintype Ω]

def Balanced (e : Ω → E) := ∀ x y : E, mass e x = mass e y

/-- An equicardinal fiber decomposition. The first coordinate records
    all unread information. -/
theorem Balanced.frame {e : Ω → E} [Nonempty E] (h : Balanced e) :
    ∃ (A : Type) (_ : Fintype A) (L : A × E ≃ Ω), ∀ x, (L.symm x).2 = e x := by
  classical
  let A := {x // e x = Classical.choice (inferInstance : Nonempty E)}
  have hc (s : E) : Fintype.card A = Fintype.card {x // e x = s} := by
    have ht := h (Classical.choice (inferInstance : Nonempty E)) s
    unfold mass at ht
    simp only [Nat.card_eq_fintype_card,Nat.cast_inj] at ht
    exact ht
  let u (s : E) := Fintype.equivOfCardEq (hc s)
  let f (p : A × E) := (u p.2 p.1).val
  have he (p : A × E) : e (f p) = p.2 := (u p.2 p.1).property
  have hb : Bijective f := by
    constructor
    · rintro ⟨x,i⟩ ⟨y,j⟩ hxy
      have h' : i = j := (he (x,i)).symm.trans ((congrArg e hxy).trans (he (y,j)))
      subst j
      exact Prod.ext ((u i).injective (Subtype.ext hxy)) rfl
    intro y
    obtain ⟨x,hx⟩ := (u (e y)).surjective ⟨y,rfl⟩
    exact ⟨(x,e y),congrArg Subtype.val hx⟩
  let L := Equiv.ofBijective f hb
  refine ⟨A,inferInstance,L,fun x => ?_⟩
  exact (he (L.symm x)).symm.trans (congrArg e (L.apply_symm_apply x))

theorem UniformSplit.balanced_joint {e : Ω → E} {d : Ω → Y} [Fintype Y] [Nonempty Y]
    (h : UniformSplit e d) (he : Balanced e) : Balanced (fun x => (e x,d x)) := by
  rintro ⟨x,y⟩ ⟨a,b⟩
  exact mul_right_cancel₀ (show (Fintype.card Y : ℝ) ≠ 0 from (Nat.cast_pos.mpr Fintype.card_pos).ne')
    ((h.mass_joint x y).trans ((he x a).trans (h.mass_joint a b).symm))

end
end ZilberPink.Entropy
