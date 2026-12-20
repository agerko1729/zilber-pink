import ZilberPink.ScottCircuit
import ZilberPink.GroupRigidityChanges

/-! A cocycle on a generating circuit is determined by its values at the stops. -/

namespace ZilberPink.Scott

open Matrix Set Module
noncomputable section

variable {K G : Type} [Field K] [Group G] {r n : ℕ} {a : Fin n → G}
local notation "W" => (Fin r → K)

theorem sum_steps (f : Fin (n+1) → W) (he : f 0 = f (Fin.last n)) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = 0 := by
  have ht := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [←he,add_comm _ (f 0)] at ht
  rw [Finset.sum_sub_distrib,add_left_cancel ht,sub_self]

theorem constant_steps {E : Type} (f : Fin (n+1) → E)
    (h : ∀ i : Fin n, f i.succ = f i.castSucc) (i : Fin (n+1)) : f i = f 0 :=
  Fin.induction rfl (fun j e => (h j).trans e) i

variable (c : Circuit a)

theorem Circuit.everywhere {p : G → Prop} (h : ∀ i, p (c.stops i))
    (hm : ∀ g f, p g → p f → p (g*f)) (hi : ∀ g, p g → p g⁻¹) (g : G) : p g := by
  have hg : g ∈ Subgroup.closure (range c.stops) := c.generates.symm ▸ Subgroup.mem_top g
  exact Subgroup.closure_induction (p:=fun g _ => p g)
    (by rintro _ ⟨i,rfl⟩;exact h i) (show p 1 from c.start ▸ h 0)
    (fun g f _ _ => hm g f) (fun g _ => hi g) hg

theorem cocycle_one (ρ : G →* Mat K r) (u : G → W) (hu : ∀ g h, u (g*h) = u g + (ρ g).mulVec (u h)) : u 1 = 0 := by
  simpa using (hu 1 1).symm

theorem Circuit.eq_of_stops (c : Circuit a) (ρ : G →* Mat K r) (u : G → W) (hu : ∀ g h, u (g*h) = u g + (ρ g).mulVec (u h))
    (x : W) (he : ∀ i, u (c.stops i) = x - (ρ (c.stops i)).mulVec x) :
    ∀ g, u g = x - (ρ g).mulVec x := by
  apply c.everywhere (p:=fun g => u g = x - (ρ g).mulVec x) he
  · intro g h hg hh
    rw [hu,hg,hh,mulVec_sub,mulVec_mulVec,map_mul]
    abel
  intro g hg
  have ht := hu g⁻¹ g
  rw [inv_mul_cancel,cocycle_one ρ u hu,hg,mulVec_sub,mulVec_mulVec,←map_mul,inv_mul_cancel,map_one,one_mulVec] at ht
  rw [←neg_sub]
  exact eq_neg_of_add_eq_zero_left ht.symm

end
end ZilberPink.Scott
