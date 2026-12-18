import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Orbit dimensions in a common filtered vector space (§§8–9)

The filtration step is an actual subspace, usually the Hodge filtration
step `F⁰` in a complexified Lie algebra. These results use rank-nullity
on the whole space and again on the filtration step. Applying them to
generic groups requires a common marking with nested Lie algebras,
strictness of the projections, identification of the projected groups,
and constancy of the relevant dimensions along the branch. Those
geometric and Hodge-theoretic facts are outside this module.
-/

namespace ZilberPink.Filtered

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Dimension modulo the induced filtration step, as a signed integer. -/
noncomputable def rank (F U : Submodule K V) : ℤ :=
  (finrank K U : ℤ) - finrank K ↥(U ⊓ F)

/-- Strictness of the restricted map to its image at the indicated
filtration step. -/
def Strict (f : V →ₗ[K] W) (F : Submodule K V) (G : Submodule K W)
    (U : Submodule K V) : Prop :=
  (U ⊓ F).map f = U.map f ⊓ G

/-- A projection onto a filtration step in a split filtered space.
For a pure Hodge decomposition one uses projection onto the sum of
the pieces with first index at least the filtration index. -/
structure Splitting (F : Submodule K V) where
  p : V →ₗ[K] V
  lands : ∀ x, p x ∈ F
  fixes : ∀ x ∈ F, p x = x

/-- Commuting with the projections onto the filtration steps implies
strictness on any subspace stable under the source projection. -/
theorem strict_of_splitting (f : V →ₗ[K] W) {F : Submodule K V} {G : Submodule K W}
    (s : Splitting F) (t : Splitting G) {U : Submodule K V}
    (hu : ∀ x ∈ U, s.p x ∈ U) (h : ∀ x ∈ U, f (s.p x) = t.p (f x)) :
    Strict f F G U := by
  apply le_antisymm
  · rintro y ⟨x, ⟨hx, hF⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    have hy := t.lands (f x)
    rwa [← h x hx, s.fixes x hF] at hy
  · rintro y ⟨⟨x, hx, rfl⟩, hG⟩
    exact ⟨s.p x, ⟨hu x hx, s.lands x⟩, (h x hx).trans (t.fixes _ hG)⟩

theorem rank_eq_zero_of_le {F U : Submodule K V} (h : U ≤ F) : rank F U = 0 := by
  rw [rank, inf_eq_left.mpr h, sub_self]

theorem rank_top (F : Submodule K V) : rank F ⊤ = (finrank K V : ℤ) - finrank K F := by
  rw [rank, top_inf_eq, finrank_top]

variable [FiniteDimensional K V]

theorem rank_eq_quotient (F U : Submodule K V) :
    rank F U = (finrank K (↥U ⧸ F.comap U.subtype) : ℤ) := by
  have h := (F.comap U.subtype).finrank_quotient_add_finrank
  rw [← Submodule.finrank_map_subtype_eq U (F.comap U.subtype),
    Submodule.map_comap_subtype] at h
  unfold rank
  omega

theorem rank_nonneg (F U : Submodule K V) : 0 ≤ rank F U := by
  rw [rank_eq_quotient]
  exact Int.natCast_nonneg _

/-- Inclusion of filtered subspaces cannot decrease the quotient dimension. -/
theorem rank_mono (F : Submodule K V) : Monotone (rank F) := by
  intro U U' h
  have hl := Submodule.finrank_sup_add_finrank_inf_eq U F
  have hr := Submodule.finrank_sup_add_finrank_inf_eq U' F
  have hs := Submodule.finrank_mono (sup_le_sup_right h F)
  unfold rank
  omega

theorem map_add_kernel (f : V →ₗ[K] W) (U : Submodule K V) :
    finrank K (U.map f) + finrank K ↥(U ⊓ f.ker) = finrank K U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq U (f.ker.comap U.subtype),
    Submodule.map_comap_subtype] at h
  exact h

/-- Under strictness, the contribution of the forgotten list is the
quotient dimension of the kernel with its induced filtration. -/
theorem Strict.rank_sub_image {f : V →ₗ[K] W} {F : Submodule K V} {G : Submodule K W}
    {U : Submodule K V} (h : Strict f F G U) :
    rank F U - rank G (U.map f) = rank F (U ⊓ f.ker) := by
  have hfull := map_add_kernel f U
  have hfil := map_add_kernel f (U ⊓ F)
  rw [show (U ⊓ F).map f = _ from h, inf_right_comm U F f.ker] at hfil
  unfold rank
  omega

/-- The increment inequality `pg-increment` for nested joint Lie
algebras and the retained projection in a common marking. -/
theorem increment_mono {f : V →ₗ[K] W} {F : Submodule K V} {G : Submodule K W}
    {X Y : Submodule K V} (h : X ≤ Y) (hx : Strict f F G X) (hy : Strict f F G Y) :
    rank F X - rank G (X.map f) ≤ rank F Y - rank G (Y.map f) := by
  rw [hx.rank_sub_image, hy.rank_sub_image]
  exact rank_mono F (inf_le_inf_right _ h)

/-- A kernel of Hodge type `(0,0)` contributes zero to the orbit dimension. -/
theorem Strict.rank_eq_image {f : V →ₗ[K] W} {F : Submodule K V} {G : Submodule K W}
    {U : Submodule K V} (h : Strict f F G U) (hker : U ⊓ f.ker ≤ F) :
    rank F U = rank G (U.map f) := by
  have hi := h.rank_sub_image
  rw [rank_eq_zero_of_le hker] at hi
  omega

/-- Forgetting a fixed filtered kernel subtracts a constant from the
defect, independent of the dimension of the underlying locus. -/
theorem Strict.constant_defect {f : V →ₗ[K] W} {F : Submodule K V} {G : Submodule K W}
    {U N : Submodule K V} (h : Strict f F G U) (hker : U ⊓ f.ker = N) (d : ℤ) :
    rank F U - d = (rank G (U.map f) - d) + rank F N := by
  have hi := h.rank_sub_image
  rw [hker] at hi
  omega


/-- The two orbit inequalities needed for `FiberPower.Laws`. The four
numbers in a comparison can be realized in a marking chosen locally
for that comparison. There is no global choice of bases. -/
theorem orbit_of_splitting (f : V →ₗ[K] W) {F : Submodule K V} {G : Submodule K W}
    (s : Splitting F) (t : Splitting G) {X Y : Submodule K V} (h : X ≤ Y)
    (hx : ∀ x ∈ X, s.p x ∈ X) (hy : ∀ x ∈ Y, s.p x ∈ Y)
    (hc : ∀ x ∈ Y, f (s.p x) = t.p (f x))
    {aX aY aPrX aPrY : ℤ} (ex : aX = rank F X) (ey : aY = rank F Y)
    (epx : aPrX = rank G (X.map f)) (epy : aPrY = rank G (Y.map f)) :
    aX ≤ aY ∧ aX - aPrX ≤ aY - aPrY := by
  rw [ex, ey, epx, epy]
  exact ⟨rank_mono F h, increment_mono h
    (strict_of_splitting f s t hx (fun x h' => hc x (h h')))
    (strict_of_splitting f s t hy hc)⟩

section Factors

variable {ι : Type*} [Fintype ι] {C : ι → Type*}
  [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)] [∀ i, FiniteDimensional K (C i)]
  {F N : Submodule K V} (E : N ≃ₗ[K] (∀ i, C i)) (F' : ∀ i, Submodule K (C i))

omit [FiniteDimensional K V] in
/-- A product decomposition of a fixed kernel compatible with the
filtration gives the sum of its individual quotient dimensions. -/
theorem rank_of_factors (hf : ∀ x : N, (x : V) ∈ F ↔ ∀ i, E x i ∈ F' i) :
    rank F N = ∑ i, rank (F' i) ⊤ := by
  let E' : (F.comap N.subtype) →ₗ[K] (∀ i, ↥(F' i)) := {
    toFun := fun x i => ⟨E x.1 i, (hf x.1).mp x.2 i⟩
    map_add' := by intro x y; ext i; exact congrFun (E.map_add x.1 y.1) i
    map_smul' := by intro c x; ext i; exact congrFun (E.map_smul c x.1) i }
  have hb : Function.Bijective E' := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply E.injective
      funext i
      exact congrArg Subtype.val (congrFun h i)
    · intro y
      obtain ⟨x, hx⟩ := E.surjective (fun i => (y i).1)
      have hF : (x : V) ∈ F := (hf x).mpr (by rw [hx]; exact fun i => (y i).2)
      exact ⟨⟨x, hF⟩, funext fun i => Subtype.ext (congrFun hx i)⟩
  have hfil := (LinearEquiv.ofBijective E' hb).finrank_eq
  rw [← Submodule.finrank_map_subtype_eq N (F.comap N.subtype),
    Submodule.map_comap_subtype, Module.finrank_pi_fintype] at hfil
  have hfull := E.finrank_eq
  rw [Module.finrank_pi_fintype] at hfull
  simp only [rank_top, Finset.sum_sub_distrib]
  rw [rank, hfull, hfil, Nat.cast_sum, Nat.cast_sum]

/-- The shift in `constant-defect` written as a sum over the omitted
fixed factors of a strict projection. -/
theorem Strict.defect_sum {f : V →ₗ[K] W} {G : Submodule K W}
    {U : Submodule K V} (h : Strict f F G U) (hker : U ⊓ f.ker = N)
    (hf : ∀ x : N, (x : V) ∈ F ↔ ∀ i, E x i ∈ F' i) (d : ℤ) :
    rank F U - d = (rank G (U.map f) - d) + ∑ i, rank (F' i) ⊤ := by
  rw [h.constant_defect hker d, rank_of_factors E F' hf]

end Factors

end ZilberPink.Filtered
