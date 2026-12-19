import ZilberPink.ACJFinite
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Small residues and injectivity on an unread box

A small residue is one with an integral lift in the
closed symmetric interval of the given radius.
-/

namespace ZilberPink.DyadicOrbit.Readings

open Set
noncomputable section

variable {ι : Type} (M L : ι → ℕ)

def small : Set (Labels M) :=
  {x | ∀ i, ∃ z : ℤ, (z : ZMod (M i)) = x i ∧ z.natAbs ≤ L i}

theorem zero_mem_small : 0 ∈ small M L := fun i => ⟨0,by simp,by simp⟩

variable [∀ i, NeZero (M i)]

theorem sub_mem_small {x y : Labels M} (hx : x ∈ box M L) (hy : y ∈ box M L) :
    x - y ∈ small M L := by
  intro i
  refine ⟨(x i).val - (y i).val,?_,?_⟩
  · simp only [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,Pi.sub_apply]
  · have h₁ := hx i
    have h₂ := hy i
    omega

theorem injOn_of_small {H : AddSubgroup (Labels M)} (hh : (H : Set (Labels M)) ∩ small M L ⊆ {0}) :
    InjOn (QuotientAddGroup.mk' H) (box M L) := by
  intro x hx y hy he
  have ht : x - y ∈ H := by
    rw [← QuotientAddGroup.ker_mk' H,AddMonoidHom.mem_ker,map_sub,he,sub_self]
  exact sub_eq_zero.mp (hh ⟨ht,sub_mem_small M L hx hy⟩)

theorem matches_of_small [Fintype ι] (hp : ∀ i, 0 < L i) (hd : ∀ i, L i ∣ M i)
    {H : AddSubgroup (Labels M)} (hh : (H : Set (Labels M)) ∩ small M L ⊆ {0})
    {k : ℕ} (hk : 5^Fintype.card ι ≤ k) : Matches M L (QuotientAddGroup.mk' H) k :=
  matches_of_injOn M L (QuotientAddGroup.mk'_surjective H) hp hd (injOn_of_small M L hh) hk

end

end ZilberPink.DyadicOrbit.Readings
