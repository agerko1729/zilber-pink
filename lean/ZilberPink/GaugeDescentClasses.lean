import ZilberPink.GaugeDescentTuple

/-!
# Descent from countably many isomorphism classes of conjugates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace GaugeDescent

open AffineTest
variable {I : Type} [Fintype I] (R : (I → ℂ) → (I → ℂ) → Prop) (x : I → ℂ)

/-- Each individual class is a countable union of constructible sets.
There is no common bound on the degrees of the comparison data. -/
def Stratified := ∀ u, ∃ S : ℕ → Set (I → ℂ), (∀ i, Test (S i)) ∧ ∀ v, R u v ↔ ∃ i, v ∈ S i

def CountableClasses := ∃ S : Set (I → ℂ), S.Countable ∧ ∀ σ : ArithmeticAut, ∃ u ∈ S, R u (σ ∘ x)

def Descends := ∃ y : I → ℂ, (∀ i, IsAlgebraic ℚ (y i)) ∧ R x y

variable (he : Equivalence R) (hc : ∀ (σ : ArithmeticAut) u v, R u v → R (σ ∘ u) (σ ∘ v))
include he hc

theorem descends_of_countable (hs : Stratified R) (ht : CountableClasses R x) : Descends R x := by
  obtain ⟨S,ht,h⟩ := ht
  letI := ht.to_subtype
  choose W hw hv using hs
  let E (i : S × ℕ) := W i.1.val i.2
  have ho (σ : ArithmeticAut) : ∃ i, σ ∘ x ∈ E i := by
    obtain ⟨u,hu,hu'⟩ := h σ
    obtain ⟨k,hk⟩ := (hv u _).mp hu'
    exact ⟨(⟨u,hu⟩,k),hk⟩
  obtain ⟨σ,i,y,hy,hx,hy'⟩ := specialize_tuple x E (fun _ => hw _ _) ho

  have ha := he.trans (he.symm ((hv i.1.val _).mpr ⟨i.2,hx⟩)) ((hv i.1.val _).mpr ⟨i.2,hy'⟩)
  have hb := hc σ.symm _ _ ha
  have h₁ : σ.symm ∘ σ ∘ x = x := funext fun _ => σ.symm_apply_apply _
  have h₂ : σ.symm ∘ y = y := funext fun i => ArithmeticAut.fix σ.symm (hy i)
  exact ⟨y,hy,by rwa [h₁,h₂] at hb⟩

omit [Fintype I] in
theorem invariant_of_descends (hd : Descends R x) (σ : ArithmeticAut) : R x (σ ∘ x) := by
  obtain ⟨y,hy,h⟩ := hd
  have hh := hc σ _ _ h
  rw [show σ ∘ y = y from funext fun i => σ.fix (hy i)] at hh
  exact he.trans h (he.symm hh)

theorem descends_iff_countable (hs : Stratified R) : Descends R x ↔ CountableClasses R x :=
  ⟨fun hd => ⟨{x},countable_singleton _,fun σ => ⟨x,mem_singleton _,invariant_of_descends R x he hc hd σ⟩⟩,
    descends_of_countable R x he hc hs⟩

end GaugeDescent
end
end ZilberPink.Coordinates
