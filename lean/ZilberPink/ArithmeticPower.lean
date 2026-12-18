import ZilberPink.ArithmeticComparison
import ZilberPink.Realization

/-!
# Arithmetic inputs and powers of a family (§8.3)

The coordinates and the variation used on the high power
are fixed. We require a bijection of the relevant points and
identification of the eligible loci and both dimensions there.
This does not supply the family or its comparison germs.
-/

namespace ZilberPink.Coordinates

open Set

variable {X P : Type} [TopologicalSpace X] [IrreducibleSpace X]
  {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r}

structure PowerCoordinates (P X : Type) (A : Set X) where
  ambient : Set P
  q : P → X
  injective : InjOn q ambient
  image : q '' ambient = A

namespace PowerCoordinates

variable {A : Set X} (c : PowerCoordinates P X A)

def pull (Z : Subvariety X) : Set P := c.ambient ∩ c.q ⁻¹' (Z : Set X)

omit [IrreducibleSpace X] in
theorem strict {Z Y : Subvariety X} (hY : Y ∈ inside A) (h : Z < Y) :
    c.pull Z < c.pull Y := by
  refine lt_of_le_of_ne (fun _ hx => ⟨hx.1, h.le hx.2⟩) ?_
  intro he
  apply h.not_ge
  intro x hx
  have hm : x ∈ c.q '' c.ambient := c.image.symm ▸ hY hx
  obtain ⟨p, hp, rfl⟩ := hm
  have hw : p ∈ c.pull Y := ⟨hp, hx⟩
  rw [← he] at hw
  exact hw.2

def presentation (M : ProjectiveModel X n) : Chow.Presentation P where
  n := n
  ambient := c.ambient
  rep := M.rep ∘ c.q
  valid x _ := M.nonzero (c.q x)
  inj _ hx _ hy a ha he := c.injective hx hy (M.injective _ _ a ha he)

omit [IrreducibleSpace X] in
theorem defined_pull {Z : Subvariety X} (h : Chow.DefinedOverAlgebraics M.chow (Z : Set X)) :
    Chow.DefinedOverAlgebraics (c.presentation M) (c.pull Z) := by
  obtain ⟨F, hF, he⟩ := h
  refine ⟨F, hF, ?_⟩
  ext p
  change (p ∈ c.ambient ∧ c.q p ∈ (Z : Set X)) ↔ _
  simp only [he, mem_setOf_eq, ProjectiveModel.chow, mem_univ, true_and, presentation,
    Function.comp_apply]
  rfl

variable {h : M.StableOverAlgebraics} {B H : Subvariety X → ℕ}
  (e : V.ArithmeticEstimates h A B H) (hfin : Order.height (whole X) < ⊤)
  {U : Set (Set P)} {a d : Set P → ℤ}
  (hU : c.pull '' inside A = U)
  (ha : ∀ Z ∈ inside A, a (c.pull Z) = V.data.a Z)
  (hd : ∀ Z ∈ inside A, d (c.pull Z) = sdim Z)

include e hfin hU ha hd in
theorem finite_defined : (optima (fun Y => a Y - d Y) U).Finite ∧
    ∀ Z ∈ optima (fun Y => a Y - d Y) U, Chow.DefinedOverAlgebraics (c.presentation M) Z := by
  have he : optima ((fun Y => a Y - d Y) ∘ c.pull) (inside A) =
      optima V.data.e (inside A) := by
    apply optima_shift 0
    intro Z hz
    simp only [Function.comp_apply, ha Z hz, hd Z hz, add_zero]
    rfl
  have hs := optima_subset_image c.pull (fun Y => a Y - d Y) hU
    (fun _ _ _ hy hl => c.strict hy hl)
  rw [he] at hs
  refine ⟨((e.finite hfin).image _).subset hs, ?_⟩
  intro Y hy
  obtain ⟨Z, hz, rfl⟩ := hs hy
  exact c.defined_pull (e.defined_optimum hfin hz)

include e hfin hU ha hd in
/-- Package finiteness and descent for use with `fromCover`.
At this point finiteness on the power has already been proved,
so the unbounded sequence test for these new costs is vacuous. -/
theorem estimates (K : Set P → ℕ) :
    Chow.Estimates (c.presentation M) a d U (Chow.heightCost (c.presentation M)) K := by
  have hn : 0 < (c.presentation M).n := M.coordinates_pos (Classical.arbitrary X)
  have na : ∀ Z ∈ U, 0 ≤ a Z := by
    rw [← hU]
    rintro _ ⟨Z, hZ, rfl⟩
    rw [ha Z hZ]
    exact Int.natCast_nonneg _
  have nd : ∀ Z ∈ U, 0 ≤ d Z := by
    rw [← hU]
    rintro _ ⟨Z, hZ, rfl⟩
    rw [hd Z hZ]
    exact Int.natCast_nonneg _
  have hu : ∀ Z ∈ U, Z ⊆ (c.presentation M).ambient := by
    rw [← hU]
    rintro _ ⟨Z, _, rfl⟩
    exact inter_subset_left
  exact (Chow.height_estimates_iff _ K hn na nd hu).mpr (c.finite_defined e hfin hU ha hd)

end PowerCoordinates

/-- Direct transfer to every fiber, without changing the costs. -/
theorem uniform_optima_of_arithmetic_power {D E : Type} {G : FiberPower.Family D E}
    (laws : FiberPower.Laws G)
    (comp : ∀ j ≤ G.t, ∀ Y ∈ G.power (j + 1), ∃ m : ℕ, ∀ u,
      (G.components Y u).Finite ∧ (G.components Y u).ncard ≤ m)
    {A : Set X} (c : PowerCoordinates (FiberPower.Points D E) X A)
    (hU : c.pull '' inside A = G.power (G.t + 1))
    (ha : ∀ Z ∈ inside A, G.a (c.pull Z) = V.data.a Z)
    (hd : ∀ Z ∈ inside A, G.dim (c.pull Z) = sdim Z)
    {h : M.StableOverAlgebraics} {B H : Subvariety X → ℕ}
    (e : V.ArithmeticEstimates h A B H) (hfin : Order.height (whole X) < ⊤) :
    ∃ m : ℕ, ∀ b : D, (optima G.fiberDefect (G.fiber b)).Finite ∧
      (optima G.fiberDefect (G.fiber b)).ncard ≤ m :=
  FiberPower.uniform_fiber_optima laws (c.finite_defined e hfin hU ha hd).1 comp

end ZilberPink.Coordinates
