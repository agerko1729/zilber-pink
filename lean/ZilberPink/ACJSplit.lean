import ZilberPink.ACJPacking
import Mathlib.Algebra.Group.Hom.Basic

/-!
# Reading the kernel coordinate exactly

A section identifies the labels with the quotient and kernel.
The split reading records a cell of the quotient and the entire
kernel coordinate. It needs no homomorphic section.
-/

namespace ZilberPink.DyadicOrbit.Readings

open Set
noncomputable section

variable {E Q : Type} [AddCommGroup E] [AddCommGroup Q]

def IsSplit (π : E →+ Q) (s : E → E) : Prop :=
  ∃ (σ : Q → E) (c : Q → Q), Function.RightInverse σ π ∧
    ∀ u v, s u = s v ↔ c (π u) = c (π v) ∧ u - σ (π u) = v - σ (π v)

theorem IsSplit.injective_on_fiber {π : E →+ Q} {s : E → E}
    (hs : IsSplit π s) {u v : E} (he : π u = π v) (h : s u = s v) : u = v := by
  obtain ⟨σ,c,hσ,hc⟩ := hs
  have h' := ((hc u v).mp h).2
  rw [he] at h'
  exact sub_left_inj.mp h'

theorem exists_split [Finite Q] {π : E →+ Q} (hp : Function.Surjective π)
    {B : Set E} (hb : B.Nonempty) (hi : InjOn π B) :
    ∃ s : E → E, IsSplit π s ∧ Packed B s := by
  obtain ⟨C,hC,hcover⟩ := exists_packing (hb.image π)
  have h (z : Q) : ∃ c ∈ C, ∃ x ∈ B, ∃ y ∈ B, z = c + π x - π y := by
    obtain ⟨c,hc,_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,he⟩ := hcover z
    exact ⟨c,hc,x,hx,y,hy,he⟩
  choose c hc x hx y hy he using h
  choose b hπ using hp
  let σ (z : Q) := b (c z) + x z - y z
  have hσ (z : Q) : π (σ z) = z := by
    unfold σ
    rw [map_sub,map_add,hπ,← he]
  let s (u : E) := b (c (π u)) + (u - σ (π u))
  have hs (u : E) : π (s u) = c (π u) := by
    unfold s
    rw [map_add,map_sub,hπ,hσ,sub_self,add_zero]
  refine ⟨s,⟨σ,c,hσ,?_⟩,?_,?_⟩
  · intro u v
    have ht (h : s u = s v) : c (π u) = c (π v) := by rw [← hs,← hs,h]
    constructor
    · intro h
      have ht' := ht h
      refine ⟨ht',?_⟩
      change b (c (π u)) + (u - σ (π u)) = b (c (π v)) + (v - σ (π v)) at h
      rw [ht'] at h
      exact add_left_cancel h
    · rintro ⟨h₁,h₂⟩
      exact congrArg₂ (· + ·) (congrArg b h₁) h₂
  · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ a ha d hd heq
    have hh : c (π u) + π a = c (π v) + π d := by
      rw [← hs,← hs,← map_add,← map_add,heq]
    have ht := hC _ (hc _) _ (hc _) _ (mem_image_of_mem π ha) _ (mem_image_of_mem π hd) hh
    rw [ht] at hh
    have ha' := hi ha hd (add_left_cancel hh)
    rw [ha'] at heq
    exact add_right_cancel heq
  · intro u
    refine ⟨x (π u),hx _,y (π u),hy _,?_⟩
    unfold s σ
    abel

end

end ZilberPink.DyadicOrbit.Readings
