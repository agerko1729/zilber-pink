import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Abel

/-!
# Disjoint translates and the ambiguity of two readings

If translates of a box at the centers of a reading are disjoint
and every point differs from its center by a difference of box
elements, five signed copies of the box bound the overlap.
-/

namespace ZilberPink.DyadicOrbit.Readings

open Set
noncomputable section

variable {E : Type} [AddCommGroup E] {B : Set E}

def Packs (B C : Set E) : Prop :=
  ∀ c ∈ C, ∀ d ∈ C, ∀ x ∈ B, ∀ y ∈ B, c + x = d + y → c = d

theorem exists_packing [Finite E] (hB : B.Nonempty) :
    ∃ C : Set E, Packs B C ∧ ∀ z, ∃ c ∈ C, ∃ x ∈ B, ∃ y ∈ B, z = c + x - y := by
  let W := {C : Set E | Packs B C}
  have hw : W.Nonempty := ⟨∅,fun _ hx => False.elim hx⟩
  obtain ⟨C,hC,hm⟩ := W.toFinite.exists_maximal hw
  refine ⟨C,hC,fun z => ?_⟩
  by_contra hn
  have hz (c : E) (hc : c ∈ C) (x y : E) (hx : x ∈ B) (hy : y ∈ B) : z + y ≠ c + x :=
    fun he => hn ⟨c,hc,x,hx,y,hy,eq_sub_of_add_eq he⟩
  have hi : insert z C ∈ W := by
    rintro c (rfl|hc) d (rfl|hd) x hx y hy he
    · rfl
    · exact (hz _ hd _ _ hy hx he).elim
    · exact (hz _ hc _ _ hx hy he.symm).elim
    · exact hC c hc d hd x hx y hy he
  obtain ⟨x,hx⟩ := hB
  exact hz z (hm hi (subset_insert z C) (mem_insert z C)) x x hx hx rfl

structure Packed (B : Set E) (r : E → E) : Prop where
  disjoint : Packs B (range r)
  offset : ∀ z, ∃ x ∈ B, ∃ y ∈ B, z = r z + x - y

def five (B : Set E) : Set E :=
  {z | ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, ∃ e ∈ B, z = a - b - c + d + e}

def Ambiguity {X Y Z : Type} (r : X → Y) (s : X → Z) (k : ℕ) : Prop :=
  ∀ v, (s '' {x | r x = v}).ncard ≤ k

theorem Packed.ambiguity [Finite E] (hB : B.Nonempty) {k : ℕ}
    (hk : (five B).ncard ≤ k * B.ncard) {r s : E → E} (hr : Packed B r) (hs : Packed B s) :
    Ambiguity r s k := by
  intro v
  let T := s '' {x | r x = v}
  let f : E × E → E := fun p => p.1 + p.2 - v
  have hm : MapsTo f (T ×ˢ B) (five B) := by
    rintro ⟨w,e⟩ ⟨⟨z,hv,rfl⟩,he⟩
    obtain ⟨a,ha,b,hb,he₁⟩ := hr.offset z
    obtain ⟨c,hc,d,hd,he₂⟩ := hs.offset z
    refine ⟨a,ha,b,hb,c,hc,d,hd,e,he,?_⟩
    change s z + e - v = _
    rw [← hv]
    calc
      _ = (s z + c - d) - r z - c + d + e := by abel
      _ = (r z + a - b) - r z - c + d + e := by rw [← he₂,← he₁]
      _ = _ := by abel
  have hi : InjOn f (T ×ˢ B) := by
    rintro ⟨w,x⟩ ⟨⟨z,_,rfl⟩,hx⟩ ⟨w',y⟩ ⟨⟨z',_,rfl⟩,hy⟩ he
    have he' : s z + x = s z' + y := sub_left_inj.mp he
    have hu := hs.disjoint _ (mem_range_self z) _ (mem_range_self z') _ hx _ hy he'
    exact Prod.ext hu (add_left_cancel (hu ▸ he'))
  have hh := (ncard_le_ncard_of_injOn f hm hi).trans hk
  rw [ncard_prod] at hh
  exact Nat.le_of_mul_le_mul_right hh ((ncard_pos B.toFinite).mpr hB)

end

end ZilberPink.DyadicOrbit.Readings
