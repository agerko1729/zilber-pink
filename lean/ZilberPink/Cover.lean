import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.NoetherianSpace
import ZilberPink.Subvariety

/-!
# Images of subvarieties under a finite group quotient

A continuous closed surjection from a Noetherian space lifts irreducible
closed subsets, also inside a prescribed closed subset of the source.
If the fibers are orbits of a finite group acting by homeomorphisms, the
image is strictly monotone on subvarieties and preserves their heights.
This gives the `cover` and `strict` properties of the ambient reduction
for a finite Galois cover with these topological properties. Existence
of the geometric cover and the period and defect comparisons are separate.
-/

namespace ZilberPink.Cover

open Set TopologicalSpace

variable {C X : Type*} [TopologicalSpace C] [TopologicalSpace X]

/-- An irreducible set covered by finitely many closed sets lies in one. -/
private theorem one_member {I : Type*} [Finite I] {S : Set X} (hs : IsIrreducible S)
    (V : I → Set X) (hv : ∀ i, IsClosed (V i)) (hu : ∀ x ∈ S, ∃ i, x ∈ V i) :
    ∃ i, S ⊆ V i := by
  classical
  have hfin : (range V).Finite := finite_range V
  have hcl : ∀ W ∈ hfin.toFinset, IsClosed W := by
    intro W hW
    obtain ⟨i, rfl⟩ := hfin.mem_toFinset.mp hW
    exact hv i
  have he : S ⊆ ⋃₀ (hfin.toFinset : Set (Set X)) := by
    rw [hfin.coe_toFinset]
    intro x hx
    obtain ⟨i, hi⟩ := hu x hx
    exact ⟨V i, ⟨i, rfl⟩, hi⟩
  obtain ⟨W, hW, hw⟩ := isIrreducible_iff_sUnion_isClosed.mp hs hfin.toFinset hcl he
  obtain ⟨i, rfl⟩ := hfin.mem_toFinset.mp hW
  exact ⟨i, hw⟩

variable (f : C → X) (hc : Continuous f) (hk : IsClosedMap f)

/-- Direct image of a nonempty irreducible closed set under a closed
continuous map. -/
def q (Z : Subvariety C) : Subvariety X :=
  ⟨f '' (Z : Set C), Z.isIrreducible.image f hc.continuousOn, hk _ Z.isClosed⟩

theorem monotone : Monotone (q f hc hk) := fun _ _ h => image_mono h

theorem mem_inside (A : Set X) (Z : Subvariety C) :
    q f hc hk Z ∈ inside A ↔ Z ∈ inside (f ⁻¹' A) := image_subset_iff

/-- A lift can be chosen inside any closed set whose image contains
the target. Decompose the part over the target into finitely many
irreducible closed sets and take one whose image contains the target. -/
theorem lift_inside [NoetherianSpace C] {B : Set C} (hB : IsClosed B) (Y : Subvariety X)
    (hY : (Y : Set X) ⊆ f '' B) :
    ∃ W : Subvariety C, (W : Set C) ⊆ B ∧ q f hc hk W = Y := by
  obtain ⟨T, hT, htcl, htirr, heq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (hB.inter (Y.isClosed.preimage hc))
  haveI : Finite T := hT.to_subtype
  have hcov : ∀ y ∈ (Y : Set X), ∃ W : T, y ∈ f '' (W.val : Set C) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hY hy
    have hmem : x ∈ B ∩ f ⁻¹' (Y : Set X) := ⟨hx, hy⟩
    rw [heq] at hmem
    obtain ⟨W, hW, hWx⟩ := hmem
    exact ⟨⟨W, hW⟩, x, hWx, rfl⟩
  obtain ⟨W, hw⟩ := one_member Y.isIrreducible (fun W : T => f '' W.val)
    (fun W => hk _ (htcl _ W.property)) hcov
  have hsub : W.val ⊆ B ∩ f ⁻¹' (Y : Set X) := by
    rw [heq]
    exact subset_sUnion_of_mem W.property
  refine ⟨⟨W.val, htirr _ W.property, htcl _ W.property⟩, fun _ hx => (hsub hx).1, ?_⟩
  exact le_antisymm (image_subset_iff.mpr (fun _ hx => (hsub hx).2)) hw

theorem lift_le [NoetherianSpace C] (Z : Subvariety C) (Y : Subvariety X)
    (hY : Y ≤ q f hc hk Z) : ∃ W ≤ Z, q f hc hk W = Y :=
  lift_inside f hc hk Z.isClosed Y hY

theorem lift_lt [NoetherianSpace C] (Z : Subvariety C) (Y : Subvariety X)
    (hY : Y < q f hc hk Z) : ∃ W < Z, q f hc hk W = Y := by
  obtain ⟨W, hW, hq⟩ := lift_le f hc hk Z Y hY.le
  exact ⟨W, lt_of_le_of_ne hW (fun h => hY.ne (h ▸ hq.symm)), hq⟩

theorem surjective [NoetherianSpace C] (hf : Function.Surjective f) :
    Function.Surjective (q f hc hk) := by
  intro Y
  have h : (Y : Set X) ⊆ f '' univ := by rw [image_univ, hf.range_eq]; exact subset_univ _
  obtain ⟨W, _, hW⟩ := lift_inside f hc hk isClosed_univ Y h
  exact ⟨W, hW⟩

/-- The cover clause works on every input subset, including reducible sets. -/
theorem image_inside [NoetherianSpace C] (hf : Function.Surjective f) (A : Set X) :
    q f hc hk '' inside (f ⁻¹' A) = inside A := by
  ext Y
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    exact (mem_inside f hc hk A Z).mpr hZ
  · intro hY
    obtain ⟨Z, rfl⟩ := surjective f hc hk hf Y
    exact ⟨Z, (mem_inside f hc hk A Z).mp hY, rfl⟩

variable {G : Type*} [Group G] [Finite G] [MulAction G C] [ContinuousConstSMul G C]

/-- For strict monotonicity only transitivity on fibers is needed.
Irreducibility selects a single group element, whose finite order then
excludes a proper inclusion with unchanged image. -/
theorem strictMono (horb : ∀ a b, f a = f b → ∃ g : G, g • a = b) :
    StrictMono (q f hc hk) := by
  intro Z W hZW
  refine lt_iff_le_not_ge.mpr ⟨monotone f hc hk hZW.le, ?_⟩
  intro hq
  have hcov : ∀ x ∈ (W : Set C), ∃ g : G, g • x ∈ Z := by
    intro x hx
    obtain ⟨y, hy, he⟩ := hq ⟨x, hx, rfl⟩
    obtain ⟨g, hg⟩ := horb x y he.symm
    exact ⟨g, hg ▸ hy⟩
  obtain ⟨g, hg⟩ := one_member W.isIrreducible (fun g : G => (g • ·) ⁻¹' (Z : Set C))
    (fun g => Z.isClosed.preimage (continuous_const_smul g)) hcov
  apply not_le_of_gt hZW
  intro x hx
  have hpow (n : ℕ) : g ^ (n + 1) • x ∈ Z := by
    induction n with
    | zero => simpa using hg hx
    | succ n ih =>
      rw [pow_succ', mul_smul]
      exact hg (hZW.le ih)
  have hn : 0 < orderOf g := orderOf_pos g
  have h := hpow (orderOf g - 1)
  rwa [Nat.sub_add_cancel hn, pow_orderOf_eq_one, one_smul] at h

/-- Equality of heights includes the infinite case and uses liftability
of every smaller endpoint of a chain. -/
theorem height_eq [NoetherianSpace C] (horb : ∀ a b, f a = f b → ∃ g : G, g • a = b)
    (Z : Subvariety C) : Order.height (q f hc hk Z) = Order.height Z :=
  (Order.height_eq_of_strictMono _ (strictMono f hc hk horb) (lift_lt f hc hk) Z).symm

theorem sdim_eq [NoetherianSpace C] (horb : ∀ a b, f a = f b → ∃ g : G, g • a = b)
    (Z : Subvariety C) : sdim (q f hc hk Z) = sdim Z := by
  simp only [sdim, height_eq f hc hk horb]

/-- Every lift occurs among the finitely many irreducible closed pieces
of the inverse image. A strict enlargement there would contradict strict
monotonicity of the image. -/
theorem finite_lifts [NoetherianSpace C] (horb : ∀ a b, f a = f b → ∃ g : G, g • a = b)
    (Y : Subvariety X) : {Z | q f hc hk Z = Y}.Finite := by
  obtain ⟨T, hT, htcl, htirr, heq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (Y.isClosed.preimage hc)
  haveI : Finite T := hT.to_subtype
  let piece (W : T) : Subvariety C := ⟨W.val, htirr _ W.property, htcl _ W.property⟩
  apply (finite_range piece).subset
  intro Z hZ
  change q f hc hk Z = Y at hZ
  have hcov : ∀ x ∈ (Z : Set C), ∃ W : T, x ∈ W.val := by
    intro x hx
    have hmem : x ∈ f ⁻¹' (Y : Set X) := by rw [← hZ]; exact ⟨x, hx, rfl⟩
    rw [heq] at hmem
    obtain ⟨W, hw, hxw⟩ := hmem
    exact ⟨⟨W, hw⟩, hxw⟩
  obtain ⟨W, hw⟩ := one_member Z.isIrreducible (fun W : T => W.val)
    (fun W => htcl _ W.property) hcov
  have hle : q f hc hk (piece W) ≤ q f hc hk Z := by
    rw [hZ]
    apply image_subset_iff.mpr
    rw [heq]
    exact subset_sUnion_of_mem W.property
  refine ⟨W, ?_⟩
  by_contra hne
  exact (not_lt_of_ge hle) (strictMono f hc hk horb (lt_of_le_of_ne hw (Ne.symm hne)))

end ZilberPink.Cover
