import ZilberPink.MixedWordsSteps
import ZilberPink.MixedWordsLift

/-!
# The trace of every word in three orthogonal generators
-/

namespace ZilberPink.Fuchsian.MixedWords

open Coordinates Matrix FrickeSpin Set
noncomputable section

variable {G : Type*} [Group G] (ρ : G → Mat 3) {S : Subgroup G}
  (ho : ρ 1 = 1) (hm : ∀ x ∈ S, ∀ y ∈ S, ρ (x*y) = ρ x * ρ y)

include hm in
private theorem lift_product {x y : G} (hx : x ∈ S) (hy : y ∈ S) {p q : H}
    (h : Lifted (ρ x) p) (h' : Lifted (ρ y) q) : Lifted (ρ (x*y)) (p*q) := by
  rw [hm _ hx _ hy]
  exact h.mul h'

include ho hm in
private theorem lift_inverse {x : G} (hx : x ∈ S) {q : H} (h : Lifted (ρ x) q) :
    Lifted (ρ x⁻¹) (star q) :=
  h.reverse (by rw [← hm _ (S.inv_mem hx) _ hx,inv_mul_cancel,ho])

include ho hm in
theorem triple_words {a b c : G} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hρ : ∀ g ∈ S, (ρ g).transpose*ρ g = 1)
    (ha' : IsAlgebraic ℚ (ρ a).trace) (hb' : IsAlgebraic ℚ (ρ b).trace)
    (hc' : IsAlgebraic ℚ (ρ c).trace) (ht : IsAlgebraic ℚ (ρ (a*b*c)).trace)
    (hf : IsAlgebraic ℚ (ρ (b*c⁻¹)).trace) (hg : IsAlgebraic ℚ (ρ (c*a*b⁻¹*a⁻¹)).trace)
    {w : G} (hw : w ∈ Subgroup.closure ({a,b,c} : Set G)) : IsAlgebraic ℚ (ρ w).trace := by
  obtain ⟨p,hp⟩ := lift_exists (hρ a ha)
  obtain ⟨q,hq⟩ := lift_exists (hρ b hb)
  obtain ⟨r,hr⟩ := lift_exists (hρ c hc)
  have hp' := hp.algebraic.mp ha'
  have hq' := hq.algebraic.mp hb'
  have hr' := hr.algebraic.mp hc'
  have hi := (lift_product ρ hm (S.mul_mem ha hb) hc (lift_product ρ hm ha hb hp hq) hr).algebraic.mp ht
  have hj := (lift_product ρ hm hb (S.inv_mem hc) hq (lift_inverse ρ ho hm hc hr)).algebraic.mp hf
  have hk := (lift_product ρ hm (S.mul_mem (S.mul_mem hc ha) (S.inv_mem hb)) (S.inv_mem ha)
    (lift_product ρ hm (S.mul_mem hc ha) (S.inv_mem hb) (lift_product ρ hm hc ha hr hp) (lift_inverse ρ ho hm hb hq))
    (lift_inverse ρ ho hm ha hp)).algebraic.mp hg
  obtain ⟨hpq,hpr,hqr⟩ := recover_pairs hp.unit hq.unit hr.unit hp' hq' hr' hi hj hk
  have he {g : G} (h : g ∈ ({a,b,c} : Set G)) :
      ∃ u, Lifted (ρ g) u ∧ IsAlgebraic ℚ u.re ∧ ∀ v, Words p q r v → Words p q r (v*u) := by
    rcases h with rfl|rfl|rfl
    · exact ⟨p,hp,hp',fun v hv => hv.first hp.unit hp'⟩
    · exact ⟨q,hq,hq',fun v hv => hv.step hp' hq' hpq (fun u hu => hu.first hq.unit hq')⟩
    exact ⟨r,hr,hr',fun v hv => hv.step hp' hr' hpr (fun u hu => hu.second hr.unit hq' hr' hqr)⟩
  have hS : ({a,b,c} : Set G) ⊆ S := by rintro g (rfl|rfl|rfl) <;> assumption
  have hl : Subgroup.closure ({a,b,c} : Set G) ≤ S := (Subgroup.closure_le S).mpr hS
  let P := fun g => ∃ v, Lifted (ρ g) v ∧ Words p q r v
  have hP : P w := by
    refine Subgroup.closure_induction_right (p:=fun g _ => P g) ?_ ?_ ?_ hw
    · refine ⟨1,ho.symm ▸ lifted_one,?_⟩
      simp only [Words,Algebraic,one_mul,Quaternion.re_one]
      exact ⟨⟨isAlgebraic_one,hq',hr',hqr⟩,hp',hpq,hpr,hi⟩
    · rintro g h g' h' ⟨v,hv,hv'⟩
      obtain ⟨u,hu,_,hu'⟩ := he h'
      exact ⟨v*u,lift_product ρ hm (hl h) (hS h') hv hu,hu' v hv'⟩
    rintro g h g' h' ⟨v,hv,hv'⟩
    obtain ⟨u,hu,hu₀,hu'⟩ := he h'
    exact ⟨v*star u,lift_product ρ hm (hl h) (S.inv_mem (hS h')) hv (lift_inverse ρ ho hm (hS h') hu),
      hv'.star (hu' v hv') hu₀⟩
  obtain ⟨v,hv,hv'⟩ := hP
  exact hv.algebraic.mpr hv'.1.1

end
end ZilberPink.Fuchsian.MixedWords
