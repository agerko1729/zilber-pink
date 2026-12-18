import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Recovering a fixed simple factor at a single point (§9.1)

Here `P` is the joint Lie algebra at a point, `M` its moving image
and `C i` the fixed factors. The projection onto the *joint* fixed
algebra is assumed onto. The moving kernel then contains either an
entire simple fixed coordinate axis or has zero projection there.
This does not require the factors to be pairwise nonisomorphic.

At a point witnessing the second case we construct a surjective
Lie homomorphism from `M` to `C i`. Identifying these Lie algebras
with Mumford–Tate algebras, identifying `M` inside the endomorphisms
of the moving fiber, and proving the initial surjectivity and Hodge
compatibilities are external geometric inputs.
-/

namespace ZilberPink.Fixed

variable {K P M L : Type*} [Field K] [LieRing P] [LieAlgebra K P]
  [LieRing M] [LieAlgebra K M] [LieRing L] [LieAlgebra K L]

/-- A Lie map that kills the kernel of a surjection factors through it.
If both maps are onto, the descended map is onto as well. -/
theorem descend (f : P →ₗ⁅K⁆ M) (g : P →ₗ⁅K⁆ L)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hk : ∀ x, f x = 0 → g x = 0) :
    ∃ q : M →ₗ⁅K⁆ L, Function.Surjective q ∧ ∀ x, q (f x) = g x := by
  choose s hs using hf
  let d := fun y => g (s y)
  have hd : ∀ x, d (f x) = g x := by
    intro x
    have h := hk (s (f x) - x) (by rw [map_sub, hs, sub_self])
    rwa [map_sub, sub_eq_zero] at h
  let q : M →ₗ⁅K⁆ L := {
    toFun := d
    map_add' := by
      intro x y
      rw [← hs x, ← hs y, ← map_add, hd, map_add, hd, hd]
    map_smul' := by
      intro c x
      rw [← hs x, ← map_smul, hd, map_smul, hd]
      rfl
    map_lie' := by
      intro x y
      rw [← hs x, ← hs y, ← LieHom.map_lie, hd, LieHom.map_lie, hd, hd] }
  refine ⟨q, ?_, hd⟩
  intro z
  obtain ⟨x, rfl⟩ := hg z
  exact ⟨f x, hd x⟩

variable {ι : Type*} {C : ι → Type*} [∀ i, LieRing (C i)] [∀ i, LieAlgebra K (C i)]
  (f : P →ₗ⁅K⁆ M) (g : ∀ i, P →ₗ⁅K⁆ C i)

/-- The full fixed projection is onto. Surjectivity of its individual
coordinates would allow diagonal images. -/
def JointlyOnto : Prop := Function.Surjective (fun x i => g i x)

/-- The image of the moving kernel contains the entire `i`-th axis. -/
def ContainsAxis (i : ι) : Prop :=
  ∀ z : C i, ∃ x, f x = 0 ∧ g i x = z ∧ ∀ j, j ≠ i → g j x = 0

theorem lift_axis (hg : JointlyOnto g) (i : ι) (z : C i) :
    ∃ x, g i x = z ∧ ∀ j, j ≠ i → g j x = 0 := by
  classical
  obtain ⟨x, hx⟩ := hg (Pi.single i z)
  refine ⟨x, ?_, ?_⟩
  · simpa using congrFun hx i
  · intro j hj
    simpa [hj] using congrFun hx j

/-- The part of the moving kernel supported on one axis is a Lie
ideal in that factor. Brackets can be computed using lifts. -/
def axisIdeal (hg : JointlyOnto g) (i : ι) : LieIdeal K (C i) where
  carrier := {z | ∃ x, f x = 0 ∧ g i x = z ∧ ∀ j, j ≠ i → g j x = 0}
  zero_mem' := ⟨0, map_zero _, map_zero _, fun j _ => map_zero (g j)⟩
  add_mem' := by
    rintro a b ⟨x, hx, hxi, hxj⟩ ⟨y, hy, hyi, hyj⟩
    refine ⟨x + y, by simp [hx, hy], by simp [hxi, hyi], ?_⟩
    intro j hj
    simp [hxj j hj, hyj j hj]
  smul_mem' := by
    rintro t a ⟨x, hx, hxi, hxj⟩
    refine ⟨t • x, by simp [hx], by simp [hxi], ?_⟩
    intro j hj
    simp [hxj j hj]
  lie_mem := by
    rintro a b ⟨x, hx, hxi, hxj⟩
    obtain ⟨y, hy, _⟩ := lift_axis g hg i a
    refine ⟨⁅y, x⁆, by rw [LieHom.map_lie, hx, lie_zero],
      by rw [LieHom.map_lie, hy, hxi], ?_⟩
    intro j hj
    rw [LieHom.map_lie, hxj j hj, lie_zero]

/-- Missing a simple axis forces the *whole* moving kernel to project
to zero there. Bracketing with a lift supported on that axis isolates
the coordinate. Its central elements vanish by nonabelian simplicity. -/
theorem vanishes_of_missing_axis (hg : JointlyOnto g) (i : ι) [LieAlgebra.IsSimple K (C i)]
    (hi : ¬ ContainsAxis f g i) (x : P) (hx : f x = 0) : g i x = 0 := by
  have hbot : axisIdeal f g hg i = ⊥ := by
    apply (LieAlgebra.IsSimple.eq_bot_or_eq_top _).resolve_right
    intro h
    apply hi
    intro z
    change z ∈ axisIdeal f g hg i
    rw [h]
    trivial
  have hc : g i x ∈ LieAlgebra.center K (C i) := by
    intro a
    obtain ⟨y, hy, hyj⟩ := lift_axis g hg i a
    have he : ⁅a, g i x⁆ ∈ axisIdeal f g hg i := by
      refine ⟨⁅y, x⁆, by rw [LieHom.map_lie, hx, lie_zero], by rw [LieHom.map_lie, hy], ?_⟩
      intro j hj
      rw [LieHom.map_lie, hyj j hj, zero_lie]
    rwa [hbot, LieSubmodule.mem_bot] at he
  have hc₀ : LieAlgebra.center K (C i) = ⊥ := by
    apply (LieAlgebra.IsSimple.eq_bot_or_eq_top _).resolve_right
    exact fun he => LieAlgebra.IsSimple.non_abelian K
      ((LieAlgebra.isLieAbelian_iff_center_eq_top K (C i)).mpr he)
  rwa [hc₀, LieSubmodule.mem_bot] at hc

/-- The Lie-algebra surjection of `fixed-quotient` at a point witnessing
the absence of the fixed axis from the moving kernel. -/
theorem fixed_quotient (hf : Function.Surjective f) (hg : JointlyOnto g)
    (i : ι) [LieAlgebra.IsSimple K (C i)] (hi : ¬ ContainsAxis f g i) :
    ∃ q : M →ₗ⁅K⁆ C i, Function.Surjective q ∧ ∀ x, q (f x) = g i x := by
  have hi' : Function.Surjective (g i) := by
    intro z
    obtain ⟨x, hx, _⟩ := lift_axis g hg i z
    exact ⟨x, hx⟩
  exact descend f (g i) hf hi' (vanishes_of_missing_axis f g hg i hi)


/-- A tuple supported on axes known to be full has a lift in the
moving kernel. Sum the isolated lifts in the joint algebra itself. -/
theorem lift_supported [Fintype ι] (v : ∀ i, C i)
    (hv : ∀ i, ¬ ContainsAxis f g i → v i = 0) :
    ∃ x, f x = 0 ∧ ∀ i, g i x = v i := by
  classical
  have each : ∀ i, ∃ x, f x = 0 ∧ g i x = v i ∧ ∀ j, j ≠ i → g j x = 0 := by
    intro i
    by_cases hi : ContainsAxis f g i
    · exact hi (v i)
    · rw [hv i hi]
      exact ⟨0, map_zero _, map_zero _, fun _ _ => map_zero _⟩
  choose y hy hdiag hoff using each
  refine ⟨∑ i, y i, by simp [map_sum, hy], ?_⟩
  intro i
  rw [map_sum, Finset.sum_eq_single i]
  · exact hdiag i
  · exact fun j _ hj => hoff j i hj.symm
  · simp

/-- The fixed image of the moving kernel is a sum of *whole* simple
ideals. This describes the sum by its coordinate support. -/
theorem kernel_coordinates [Fintype ι] [∀ i, LieAlgebra.IsSimple K (C i)]
    (hg : JointlyOnto g) (v : ∀ i, C i) :
    (∃ x, f x = 0 ∧ ∀ i, g i x = v i) ↔ ∀ i, ¬ ContainsAxis f g i → v i = 0 := by
  refine ⟨?_, lift_supported f g v⟩
  rintro ⟨x, hx, he⟩ i hi
  rw [← he i]
  exact vanishes_of_missing_axis f g hg i hi x hx

section Family

variable {S : Type*} {A J : S → Type*}
  [∀ s, LieRing (A s)] [∀ s, LieAlgebra K (A s)]
  [∀ s, LieRing (J s)] [∀ s, LieAlgebra K (J s)]
  (π : ∀ s, A s →ₗ⁅K⁆ J s) (γ : ∀ s i, A s →ₗ⁅K⁆ C i)

/-- The factors to retain, detected at at least one point of the family. -/
def retained : Set ι := {i | ∃ s, ¬ ContainsAxis (π s) (γ s) i}

/-- After retaining the moving image and the designated fixed factors,
the kernel has precisely the omitted axes as its fixed coordinates at
*every* point. If the joint algebra embeds into the moving and fixed
product, these coordinates completely identify its kernel. -/
theorem omitted_coordinates [Fintype ι] (s : S) (v : ∀ i, C i) :
    (∃ x, π s x = 0 ∧ (∀ i ∈ retained π γ, γ s i x = 0) ∧ ∀ i, γ s i x = v i) ↔
      ∀ i ∈ retained π γ, v i = 0 := by
  constructor
  · rintro ⟨x, _, hx, he⟩ i hi
    rw [← he i, hx i hi]
  · intro hv
    obtain ⟨x, hx, he⟩ := lift_supported (π s) (γ s) v (fun i hi => hv i ⟨s, hi⟩)
    exact ⟨x, hx, fun i hi => (he i).trans (hv i hi), he⟩

/-- Each retained simple factor is a Lie quotient of *one* moving
image. The witnessing points may differ from factor to factor. -/
theorem retained_quotient (hπ : ∀ s, Function.Surjective (π s))
    (hγ : ∀ s, JointlyOnto (γ s)) {i : ι} [LieAlgebra.IsSimple K (C i)]
    (hi : i ∈ retained π γ) :
    ∃ (s : S) (q : J s →ₗ⁅K⁆ C i), Function.Surjective q ∧ ∀ x, q (π s x) = γ s i x := by
  obtain ⟨s, hs⟩ := hi
  obtain ⟨q, hq⟩ := fixed_quotient (π s) (γ s) (hπ s) (hγ s) i hs
  exact ⟨s, q, hq⟩

/-- The linear projection retaining the moving and interacting factors. -/
def projectRetained (s : S) : A s →ₗ[K] (J s × (∀ i : retained π γ, C i)) :=
  (π s).toLinearMap.prod (LinearMap.pi fun i => (γ s i).toLinearMap)

theorem mem_ker_projectRetained (s : S) (x : A s) :
    x ∈ (projectRetained π γ s).ker ↔ π s x = 0 ∧ ∀ i ∈ retained π γ, γ s i x = 0 := by
  constructor
  · intro h
    change (projectRetained π γ s) x = 0 at h
    exact ⟨congrArg Prod.fst h, fun i hi => congrFun (congrArg Prod.snd h) ⟨i, hi⟩⟩
  · rintro ⟨hπ, hγ⟩
    exact Prod.ext hπ (funext fun i => hγ i.1 i.2)

/-- Read the omitted coordinates of a vector in the kernel. -/
def projectOmitted (s : S) :
    ↥(projectRetained π γ s).ker →ₗ[K] (∀ i : ↥(retained π γ)ᶜ, C i) :=
  LinearMap.pi fun i => (γ s i).toLinearMap.domRestrict _

/-- If the joint algebra embeds in the product, the omitted fixed
coordinates identify the kernel linearly with their whole product.
This gives the vector-space isomorphism used for the constant shift. -/
theorem projectOmitted_bijective [Fintype ι] (s : S)
    (hinj : Function.Injective (fun x => (π s x, fun i => γ s i x))) :
    Function.Bijective (projectOmitted π γ s) := by
  classical
  constructor
  · intro x y h
    obtain ⟨hπx, hγx⟩ := (mem_ker_projectRetained π γ s x.1).mp x.2
    obtain ⟨hπy, hγy⟩ := (mem_ker_projectRetained π γ s y.1).mp y.2
    apply Subtype.ext
    apply hinj
    refine Prod.ext (hπx.trans hπy.symm) (funext fun i => ?_)
    by_cases hi : i ∈ retained π γ
    · exact (hγx i hi).trans (hγy i hi).symm
    · exact congrFun h ⟨i, hi⟩
  · intro y
    let v := fun i => if hi : i ∈ retained π γ then 0 else y ⟨i, hi⟩
    obtain ⟨x, hx, hγx, he⟩ :=
      (omitted_coordinates π γ s v).mpr (fun i hi => dif_pos hi)
    refine ⟨⟨x, (mem_ker_projectRetained π γ s x).mpr ⟨hx, hγx⟩⟩, ?_⟩
    funext i
    exact (he i).trans (dif_neg i.2)

end Family


section ScalarExtension

open scoped TensorProduct

variable (E : Type*) [Field E] [Algebra K E]
  {f : P →ₗ⁅K⁆ M} {g : P →ₗ⁅K⁆ L} {q : M →ₗ⁅K⁆ L}

/-- The descended rational map still makes the diagram commute after
extension of scalars. -/
theorem descend_baseChange (hq : ∀ x, q (f x) = g x) :
    (q.toLinearMap.baseChange E).comp (f.toLinearMap.baseChange E) =
      g.toLinearMap.baseChange E := by
  rw [← LinearMap.baseChange_comp]
  congr 1
  exact LinearMap.ext hq

/-- Equivariance at one element of an acting group descends through the
surjection, also after extending the field. Apply this to every element
of the Hodge torus, with the conjugation actions at the witness point. -/
theorem descend_equivariance (hf : Function.Surjective f) (hq : ∀ x, q (f x) = g x)
    (p : E ⊗[K] P → E ⊗[K] P) (m : E ⊗[K] M → E ⊗[K] M)
    (l : E ⊗[K] L → E ⊗[K] L)
    (hf' : ∀ x, f.toLinearMap.baseChange E (p x) = m (f.toLinearMap.baseChange E x))
    (hg' : ∀ x, g.toLinearMap.baseChange E (p x) = l (g.toLinearMap.baseChange E x)) :
    ∀ y, q.toLinearMap.baseChange E (m y) = l (q.toLinearMap.baseChange E y) := by
  have he : ∀ x, q.toLinearMap.baseChange E (f.toLinearMap.baseChange E x) =
      g.toLinearMap.baseChange E x :=
    fun x => LinearMap.congr_fun (descend_baseChange E hq) x
  intro y
  obtain ⟨x, rfl⟩ := LinearMap.baseChange_surjective E (g := f.toLinearMap) hf y
  rw [← hf', he, he, hg']

/-- If both original maps send a filtration step onto the corresponding
step on their targets, so does the scalar extension of the quotient. -/
theorem descend_filtration (hq : ∀ x, q (f x) = g x)
    (U : Submodule E (E ⊗[K] P)) (V : Submodule E (E ⊗[K] M))
    (W : Submodule E (E ⊗[K] L))
    (hf' : U.map (f.toLinearMap.baseChange E) = V)
    (hg' : U.map (g.toLinearMap.baseChange E) = W) :
    V.map (q.toLinearMap.baseChange E) = W := by
  rw [← hf', ← Submodule.map_comp, descend_baseChange E hq, hg']

end ScalarExtension

end ZilberPink.Fixed
