import ZilberPink.Order

/-!
# Transfer of source optimality (§§8–9)

`U` and `V` specify the eligible irreducible subvarieties on each side.
A finite cover acts on subvarieties by taking images. The graph embedding
of §8.3 acts by an order isomorphism onto its image.
-/

namespace ZilberPink

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- A constant summand of the defect can be removed, even if it is negative. -/
theorem optima_shift {U : Set α} {d e : α → ℤ} (c : ℤ)
    (eqn : ∀ x ∈ U, d x = e x + c) : optima d U = optima e U := by
  ext x
  constructor
  · rintro ⟨hx, hd⟩
    refine ⟨hx, fun y hy hxy => ?_⟩
    have h := hd y hy hxy
    rw [eqn x hx, eqn y hy] at h
    omega
  · rintro ⟨hx, he⟩
    refine ⟨hx, fun y hy hxy => ?_⟩
    rw [eqn x hx, eqn y hy]
    have := he y hy hxy
    omega

/-- Projection to a Hodge subquotient. The residual dimension must be
nondecreasing along inclusions. A pointwise upper bound is insufficient. -/
theorem optima_subset_of_increments (U : Set α) (d e : α → ℤ)
    (gain : ∀ x ∈ U, ∀ y ∈ U, x < y → d y - d x ≤ e y - e x) :
    optima d U ⊆ optima e U := by
  rintro x ⟨hx, hd⟩
  refine ⟨hx, fun y hy hxy => ?_⟩
  have := hd y hy hxy
  have := gain x hx y hy hxy
  omega

/-- Defect is taken on the graph itself when the original map has
positive-dimensional fibers. -/
theorem optima_on_image (U : Set α) (ι : α ↪o β) (d : β → ℤ) :
    optima d (ι '' U) = ι '' optima (d ∘ ι) U := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    refine ⟨x, ⟨hx, fun y hy hxy => ?_⟩, rfl⟩
    exact h (ι y) ⟨y, hy, rfl⟩ (ι.lt_iff_lt.mpr hxy)
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hxy
    exact h y hy (ι.lt_iff_lt.mp hxy)

/-- Sufficient geometric facts for descent from a finite cover. Every
candidate lifts, and every strict enlargement projects to a strict
enlargement. Neither uniqueness of lifts nor normality is assumed. -/
theorem optima_subset_image {U : Set α} {V : Set β} (q : α → β)
    (d : β → ℤ) (cover : q '' U = V)
    (strict : ∀ x ∈ U, ∀ y ∈ U, x < y → q x < q y) :
    optima d V ⊆ q '' optima (d ∘ q) U := by
  subst V
  rintro z ⟨⟨x, hx, rfl⟩, hd⟩
  refine ⟨x, ⟨hx, fun y hy hxy => ?_⟩, rfl⟩
  exact hd (q y) ⟨y, hy, rfl⟩ (strict x hx y hy hxy)

/-- Compose graph embedding, Hodge subquotient, removal of inactive factors
and descent through the cover. Here `r` is the nondecreasing residual
dimension of the graph system and `c` the sum of inactive dimensions.
This proves the order step only, given the two dimension formulas. -/
theorem finite_optima_of_realization {γ : Type*} [PartialOrder γ]
    {U : Set α} {V : Set β} (q : α → β) (ι : α ↪o γ)
    (d : β → ℤ) (ambient : γ → ℤ) (moving r : α → ℤ) (c : ℤ)
    (cover : q '' U = V)
    (strict : ∀ x ∈ U, ∀ y ∈ U, x < y → q x < q y)
    (inactive : ∀ x ∈ U, d (q x) = moving x + c)
    (residual : ∀ x ∈ U, ambient (ι x) = moving x + r x)
    (inc : ∀ x ∈ U, ∀ y ∈ U, x < y → r x ≤ r y)
    (finite : (optima ambient (ι '' U)).Finite) :
    (optima d V).Finite := by
  rw [optima_on_image] at finite
  have hgraph : (optima (ambient ∘ ι) U).Finite :=
    finite.of_finite_image ι.injective.injOn
  have hm : (optima moving U).Finite := hgraph.subset (optima_subset_of_increments
    U moving (ambient ∘ ι) (by
      intro x hx y hy hxy
      change moving y - moving x ≤ ambient (ι y) - ambient (ι x)
      rw [residual x hx, residual y hy]
      have := inc x hx y hy hxy
      omega))
  rw [← optima_shift (d := d ∘ q) c inactive] at hm
  exact (hm.image q).subset (optima_subset_image q d cover strict)

end ZilberPink
