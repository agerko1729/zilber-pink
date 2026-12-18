import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Algebraic steps in arithmetic extension (§4)

We work inside the associative algebra spanned by the geometric matrices.
This gives a direct proof of the uniqueness and extension steps of Lemma 4.2
using invariant traces and nondegeneracy of the trace pairing. Nondegeneracy
is an explicit input, as is the identification of the moving Lie algebra
with the tangent space of the Zariski closure. The inputs do not include
intertwiners or a representation of the ambient group.

For Proposition 4.1 we give the group-theoretic specialization criterion,
the density and inertia argument, and transfer across the local model
quotient. The étale comparisons giving the hypotheses, construction of
a global model, and punctual purity remain outside the file.
-/

namespace ZilberPink.Arithmetic

noncomputable section

variable {K Γ A : Type*} [Field K] [Group Γ] [Ring A] [Algebra K A]
  {N : Subgroup Γ} [N.Normal]

/-- Conjugation of a normal subgroup by the ambient group. -/
abbrev conj (N : Subgroup Γ) [N.Normal] : Γ →* MulAut N := MulAut.conjNormal

/-- The geometric representation in its span algebra, together with the
trace hypotheses. In the matrix application `tr` is the restriction of
the original matrix trace. -/
structure TraceData (K : Type*) (N : Subgroup Γ) (A : Type*)
    [Field K] [N.Normal] [Ring A] [Algebra K A] where
  ρ : N →* A
  tr : A →ₗ[K] K
  spans : Submodule.span K (Set.range ρ) = ⊤
  nondegenerate : ∀ x : A, (∀ y, tr (x * y) = 0) → x = 0
  invariant : ∀ (g : Γ) (n : N), tr (ρ (conj N g n)) = tr (ρ n)

/-! ## Nondegeneracy after a splitting extension -/

section Splitting

variable {B E : Type*} [Fintype B] [Field E] {d : B → ℕ}

abbrev Blocks (E : Type*) (d : B → ℕ) := ∀ i, Matrix (Fin (d i)) (Fin (d i)) E

/-- The trace with the multiplicities of the simple constituents. -/
def weightedTrace (w : B → E) : Blocks E d →ₗ[E] E where
  toFun x := ∑ i, w i * (x i).trace
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

theorem weighted_nondegenerate (w : B → E) (hw : ∀ i, w i ≠ 0) (x : Blocks E d)
    (hz : ∀ y, weightedTrace w (x * y) = 0) : x = 0 := by
  classical
  funext i
  change x i = 0
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro t
  have he := hz (Pi.single i t)
  change ∑ j, w j * (x j * (Pi.single i t : Blocks E d) j).trace = 0 at he
  rw [Finset.sum_eq_single i] at he
  · simpa [hw i] using he
  · intro j _ hne
    simp [hne]
  · simp

/-- Nondegeneracy descends along a faithful block realization whose extended
span is the full product. This proves the matrix-pairing calculation of
§2.1 from the splitting and trace formula. It also supplies the
`nondegenerate` input used below. -/
theorem nondegenerate_of_blocks (j : A →+* Blocks E d) (hj : Function.Injective j)
    (hspan : Submodule.span E (Set.range j) = ⊤) (w : B → E) (hw : ∀ i, w i ≠ 0)
    (tr : A →ₗ[K] K) (f : K →+* E) (htr : ∀ x, f (tr x) = weightedTrace w (j x)) :
    ∀ x : A, (∀ y, tr (x * y) = 0) → x = 0 := by
  intro x hx
  apply hj
  rw [map_zero]
  apply weighted_nondegenerate w hw
  intro y
  have hy : y ∈ Submodule.span E (Set.range j) := by rw [hspan]; exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    rw [← map_mul, ← htr, hx, map_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [mul_smul_comm, map_smul, ha, smul_zero]

end Splitting

namespace TraceData

variable (D : TraceData K N A)

theorem mem_span (x : A) : x ∈ Submodule.span K (Set.range D.ρ) := by
  rw [D.spans]
  exact Submodule.mem_top

theorem separates {x y : A} (h : ∀ n, D.tr (x * D.ρ n) = D.tr (y * D.ρ n)) : x = y := by
  apply sub_eq_zero.mp
  apply D.nondegenerate
  intro z
  have hz := D.mem_span z
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, rfl⟩ := hz
    rw [sub_mul, map_sub, h, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [mul_smul_comm, map_smul, hx, smul_zero]

/-- Pair against the geometric generators before and after conjugation. -/
def Transfers (g : Γ) (x y : A) : Prop :=
  ∀ n, D.tr (y * D.ρ (conj N g n)) = D.tr (x * D.ρ n)

theorem transfers_generator (g : Γ) (n : N) :
    D.Transfers g (D.ρ n) (D.ρ (conj N g n)) := by
  intro m
  rw [← map_mul, ← map_mul, D.invariant, map_mul]

theorem transfers_add {g : Γ} {x y z w : A}
    (h : D.Transfers g x y) (h' : D.Transfers g z w) :
    D.Transfers g (x + z) (y + w) := by
  intro n
  rw [add_mul, add_mul, map_add, map_add, h n, h' n]

theorem transfers_smul {g : Γ} {x y : A} (r : K) (h : D.Transfers g x y) :
    D.Transfers g (r • x) (r • y) := by
  intro n
  rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, h n]

theorem transfers_exists (g : Γ) (x : A) : ∃ y, D.Transfers g x y := by
  have hx := D.mem_span x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact ⟨_, D.transfers_generator g n⟩
  | zero => exact ⟨0, fun _ => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, D.transfers_add hx hy⟩
  | smul r a _ ha =>
    obtain ⟨x, hx⟩ := ha
    exact ⟨r • x, D.transfers_smul r hx⟩

theorem transfers_unique {g : Γ} {x y z : A}
    (h : D.Transfers g x y) (h' : D.Transfers g x z) : y = z := by
  apply D.separates
  intro n
  obtain ⟨m, rfl⟩ := (conj N g).surjective n
  exact (h m).trans (h' m).symm

/-- The unique linear extension of the prescribed permutation of geometric matrices. -/
def linear (g : Γ) : Module.End K A where
  toFun x := (D.transfers_exists g x).choose
  map_add' x y := D.transfers_unique (D.transfers_exists g (x + y)).choose_spec
    (D.transfers_add (D.transfers_exists g x).choose_spec (D.transfers_exists g y).choose_spec)
  map_smul' r x := D.transfers_unique (D.transfers_exists g (r • x)).choose_spec
    (D.transfers_smul r (D.transfers_exists g x).choose_spec)

theorem linear_generator (g : Γ) (n : N) : D.linear g (D.ρ n) = D.ρ (conj N g n) :=
  D.transfers_unique (D.transfers_exists g (D.ρ n)).choose_spec (D.transfers_generator g n)

theorem linear_unique (g : Γ) (f : Module.End K A)
    (h : ∀ n, f (D.ρ n) = D.ρ (conj N g n)) : D.linear g = f :=
  LinearMap.ext_on_range D.spans (fun n => (D.linear_generator g n).trans (h n).symm)

/-- Uniqueness on the span gives the group law without any coherent choice
of intertwining matrices. -/
def action : Γ →* Module.End K A where
  toFun := D.linear
  map_one' := D.linear_unique _ _ (by simp)
  map_mul' g h := D.linear_unique _ _ (by
    intro n
    change D.linear g (D.linear h (D.ρ n)) = _
    rw [D.linear_generator, D.linear_generator, map_mul]
    rfl)

theorem action_generator (g : Γ) (n : N) : D.action g (D.ρ n) = D.ρ (conj N g n) :=
  D.linear_generator g n

theorem action_one (g : Γ) : D.action g 1 = 1 := by
  simpa using D.action_generator g 1

theorem action_trace (g : Γ) (x : A) : D.tr (D.action g x) = D.tr x := by
  have h : D.Transfers g x (D.action g x) := (D.transfers_exists g x).choose_spec
  simpa using h 1

theorem action_mul (g : Γ) (x y : A) : D.action g (x * y) = D.action g x * D.action g y := by
  have h (n : N) : D.action g (x * D.ρ n) = D.action g x * D.action g (D.ρ n) := by
    rw [D.action_generator]
    refine D.transfers_unique (D.transfers_exists g (x * D.ρ n)).choose_spec ?_
    intro m
    have ht : D.Transfers g x (D.action g x) := (D.transfers_exists g x).choose_spec
    simpa only [map_mul, mul_assoc] using ht (n * m)
  have hy := D.mem_span y
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    exact h n
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
  | smul r a _ ha => rw [mul_smul_comm, map_smul, ha, map_smul, mul_smul_comm]

/-- On the geometric group the action is inner, by the original matrices. -/
theorem action_inner (n : N) (x : A) :
    D.action (n : Γ) x = D.ρ n * x * D.ρ n⁻¹ := by
  have hx := D.mem_span x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    rw [D.action_generator]
    change D.ρ (n * m * n⁻¹) = _
    rw [map_mul, map_mul]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, mul_add, add_mul]
  | smul r a _ ha => rw [map_smul, ha, mul_smul_comm, smul_mul_assoc]

end TraceData

/-! ## Polynomial equations on the matrix span -/

/-- Vanishing of a polynomial in finitely many linear coordinates. -/
def Vanishes (s : Set A) {d : ℕ} (v : Fin d → A →ₗ[K] K)
    (p : MvPolynomial (Fin d) K) : Prop :=
  ∀ x ∈ s, MvPolynomial.eval (fun i => v i x) p = 0

/-- Membership in the common zero locus of all polynomial relations.
For a matrix space this is ordinary affine Zariski closure over `K`. -/
def InClosure (K : Type*) [Field K] [Algebra K A] (s : Set A) (x : A) : Prop :=
  ∀ d (v : Fin d → A →ₗ[K] K) (p : MvPolynomial (Fin d) K),
    Vanishes s v p → MvPolynomial.eval (fun i => v i x) p = 0

/-- Tangency at the identity, expressed by formal directional derivatives
of the same polynomial equations. -/
def Tangent (K : Type*) [Field K] [Algebra K A] (s : Set A) (x : A) : Prop :=
  ∀ d (v : Fin d → A →ₗ[K] K) (p : MvPolynomial (Fin d) K),
    Vanishes s v p →
      ∑ i, MvPolynomial.eval (fun j => v j 1) (MvPolynomial.pderiv i p) * v i x = 0

theorem closure_mem_span {s : Set A} {x : A} (hx : InClosure K s x) :
    x ∈ Submodule.span K s := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (Submodule.span K s) x).mp
  intro φ hφ
  have h : Vanishes s (fun _ : Fin 1 => φ) (MvPolynomial.X 0) := by
    intro y hy
    rw [MvPolynomial.eval_X]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ y (Submodule.subset_span hy)
  simpa using hx 1 _ _ h

theorem tangent_mem_span {s : Set A} {x : A} (hx : Tangent K s x) :
    x ∈ Submodule.span K s := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (Submodule.span K s) x).mp
  intro φ hφ
  have h : Vanishes s (fun _ : Fin 1 => φ) (MvPolynomial.X 0) := by
    intro y hy
    rw [MvPolynomial.eval_X]
    exact (Submodule.mem_dualAnnihilator φ).mp hφ y (Submodule.subset_span hy)
  simpa using hx 1 _ _ h

namespace TraceData

variable (D : TraceData K N A)

theorem pullback (g : Γ) {d : ℕ} {v : Fin d → A →ₗ[K] K} {p : MvPolynomial (Fin d) K}
    (hv : Vanishes (Set.range D.ρ) v p) :
    Vanishes (Set.range D.ρ) (fun i => (v i).comp (D.action g)) p := by
  rintro _ ⟨n, rfl⟩
  simpa only [LinearMap.comp_apply, D.action_generator] using hv _ ⟨conj N g n, rfl⟩

theorem closure_stable (g : Γ) {x : A} (hx : InClosure K (Set.range D.ρ) x) :
    InClosure K (Set.range D.ρ) (D.action g x) := by
  intro d v p hp
  simpa only [LinearMap.comp_apply] using hx d _ p (D.pullback g hp)

/-- When the matrix group consists of the invertible points of this
Zariski closure, the linear action induces a unique action on the group.
Both directions are restrictions of linear maps in matrix coordinates. -/
theorem closure_automorphisms {J : Type*} [Group J] (j : J →* A) (hj : Function.Injective j)
    (hJ : ∀ x, x ∈ Set.range j ↔ IsUnit x ∧ InClosure K (Set.range D.ρ) x) :
    ∃! Φ : Γ →* MulAut J, ∀ g y, j (Φ g y) = D.action g (j y) := by
  have hex (g : Γ) (y : J) : ∃ y', j y' = D.action g (j y) := by
    let m : A →* A :=
      { toFun := D.action g, map_one' := D.action_one g, map_mul' := D.action_mul g }
    obtain ⟨hu, hc⟩ := (hJ _).mp ⟨y, rfl⟩
    exact (hJ _).mpr ⟨hu.map m, D.closure_stable g hc⟩
  choose F hF using hex
  have h₁ (y : J) : F 1 y = y := by
    apply hj
    rw [hF, map_one]
    rfl
  have hcomp (g h : Γ) (y : J) : F (g * h) y = F g (F h y) := by
    apply hj
    rw [hF, hF, hF, map_mul]
    rfl
  let E (g : Γ) : MulAut J :=
    { toFun := F g
      invFun := F g⁻¹
      left_inv y := by rw [← hcomp, inv_mul_cancel, h₁]
      right_inv y := by rw [← hcomp, mul_inv_cancel, h₁]
      map_mul' y z := by apply hj; rw [hF, map_mul, D.action_mul, map_mul, hF, hF] }
  let Φ : Γ →* MulAut J :=
    { toFun := E
      map_one' := MulEquiv.ext h₁
      map_mul' g h := MulEquiv.ext (hcomp g h) }
  refine ⟨Φ, hF, ?_⟩
  intro Ψ hΨ
  ext g y
  exact hj ((hΨ g y).trans (hF g y).symm)

theorem tangent_stable (g : Γ) {x : A} (hx : Tangent K (Set.range D.ρ) x) :
    Tangent K (Set.range D.ρ) (D.action g x) := by
  intro d v p hp
  simpa only [LinearMap.comp_apply, D.action_one] using hx d _ p (D.pullback g hp)

/-- Continuity on each vector follows by linearity from continuity on the
geometric matrices. In finite dimensions this gives continuous columns. -/
theorem action_continuous [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [TopologicalSpace A] [ContinuousAdd A] [ContinuousConstSMul K A]
    (hρ : Continuous D.ρ) (x : A) : Continuous (fun g => D.action g x) := by
  have hx := D.mem_span x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    simp only [D.action_generator]
    apply hρ.comp
    apply Continuous.subtype_mk
    exact (continuous_id.mul continuous_const).mul continuous_inv
  | zero => simpa only [map_zero] using (continuous_const : Continuous (fun _ : Γ => (0 : A)))
  | add a b _ _ ha hb => simpa only [map_add] using ha.add hb
  | smul r a _ ha => simpa only [map_smul] using ha.const_smul r

/-- Invariance of the integral span before intersecting with the Lie algebra. -/
theorem integral_span_stable (R : Type*) [CommRing R] [Algebra R K] [Module R A]
    [IsScalarTower R K A] (g : Γ) {x : A} (hx : x ∈ Submodule.span R (Set.range D.ρ)) :
    D.action g x ∈ Submodule.span R (Set.range D.ρ) := by
  let S := Submodule.span R (Set.range D.ρ)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    rw [D.action_generator]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero => rw [map_zero]; exact S.zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | smul r a _ ha => rw [LinearMap.map_smul_of_tower]; exact S.smul_mem r ha

variable (L : LieSubalgebra K A) (hL : ∀ x, x ∈ L ↔ Tangent K (Set.range D.ρ) x)

/-- A linear representation on the tangent Lie algebra. The group law makes
each endomorphism invertible. `lie_bracket` proves bracket preservation. -/
def lieAction : Γ →* Module.End K L where
  toFun g :=
    { toFun := fun x => ⟨D.action g x, (hL _).mpr (D.tangent_stable g ((hL _).mp x.property))⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change D.action 1 (x : A) = x
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change D.action (g * h) (x : A) = D.action g (D.action h (x : A))
    rw [map_mul]
    rfl

theorem lie_bracket (g : Γ) (x y : L) :
    D.lieAction L hL g ⁅x, y⁆ = ⁅D.lieAction L hL g x, D.lieAction L hL g y⁆ := by
  apply Subtype.ext
  change D.action g ((x : A) * y - (y : A) * x) =
    D.action g x * D.action g y - D.action g y * D.action g x
  rw [map_sub, D.action_mul, D.action_mul]

theorem lie_inner (n : N) (x : L) :
    (D.lieAction L hL (n : Γ) x : A) = D.ρ n * (x : A) * D.ρ n⁻¹ :=
  D.action_inner n x

theorem lie_continuous [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [TopologicalSpace A] [ContinuousAdd A] [ContinuousConstSMul K A]
    (hρ : Continuous D.ρ) (x : L) : Continuous (fun g => D.lieAction L hL g x) :=
  (D.action_continuous hρ (x : A)).subtype_mk _

/-- Intersect the integral span with the tangent space. Over a Noetherian
coefficient ring with fraction field `K`, an integral bound on the geometric
matrices gives a finitely generated invariant module whose `K`-span is the
entire moving Lie algebra. In the paper the bound comes from the
endomorphisms of a geometric lattice. -/
theorem invariant_lattice (R : Type*) [CommRing R] [Algebra R K] [IsFractionRing R K]
    [IsNoetherianRing R] [Module R A] [IsScalarTower R K A]
    (B : Submodule R A) (hB : B.FG) (hb : ∀ n, D.ρ n ∈ B)
    (hL : ∀ x, x ∈ L ↔ Tangent K (Set.range D.ρ) x) :
    ∃ M : Submodule R A, M.FG ∧ Submodule.span K (M : Set A) = L.toSubmodule ∧
      ∀ g x, x ∈ M → D.action g x ∈ M := by
  let S := Submodule.span R (Set.range D.ρ)
  let M := S ⊓ L.toSubmodule.restrictScalars R
  have hS : S ≤ B := Submodule.span_le.mpr (Set.range_subset_iff.mpr hb)
  refine ⟨M, hB.of_le (inf_le_left.trans hS), le_antisymm ?_ ?_, ?_⟩
  · exact Submodule.span_le.mpr (fun x hx => hx.2)
  · intro x hx
    obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span
      (nonZeroDivisors R) K _ x (D.mem_span x)
    have hm : (algebraMap R K (t : R)) • x ∈ M := by
      refine ⟨?_, L.toSubmodule.smul_mem _ hx⟩
      rw [IsScalarTower.algebraMap_smul]
      exact ht
    exact ((Submodule.span K (M : Set A)).smul_mem_iff (IsLocalization.map_units K t).ne_zero).mp
      (Submodule.subset_span hm)
  · intro g x hx
    exact ⟨D.integral_span_stable R g hx.1, (hL _).mpr (D.tangent_stable g ((hL _).mp hx.2))⟩

end TraceData

/-! ## The specialization arrows in Proposition 4.1 -/

section Specialization

variable {B C P : Type*} [Group B] [Group C] [Group P]

/-- Two homomorphisms with the same source agree up to a single inner
automorphism of the target. -/
def Conjugate (a b : B →* P) : Prop := ∃ z : P, ∀ x, MulAut.conj z (a x) = b x

variable [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace P]

/-- Surjectivity of restriction on continuous homomorphisms modulo conjugacy. -/
def Extends (f : B →* C) (P : Type*) [Group P] [TopologicalSpace P] : Prop :=
  ∀ a : B →* P, Continuous a → ∃ b : C →* P, Continuous b ∧ Conjugate a (b.comp f)

/-- Injectivity of the same restriction. -/
def Detects (f : B →* C) (P : Type*) [Group P] [TopologicalSpace P] : Prop :=
  ∀ a b : C →* P, Continuous a → Continuous b →
    Conjugate (a.comp f) (b.comp f) → Conjugate a b

/-- Test the subgroup which is the image in a quotient, then the quotient
itself. In the pro-two application both are finite two-groups, so this
proves surjectivity without choosing any maximal subgroup. -/
theorem surjective_on_quotient (f : B →* C) (hf : Continuous f)
    (p : C →* P) (hp : Continuous p) (hs : Function.Surjective p)
    (he : Extends f (p.comp f).range) (hd : Detects f P) :
    Function.Surjective (p.comp f) := by
  let V := (p.comp f).range
  let a := (p.comp f).rangeRestrict
  have ha : Continuous a := (hp.comp hf).subtype_mk _
  obtain ⟨b, hb, z, hz⟩ := he a ha
  have hh : Conjugate (p.comp f) ((V.subtype.comp b).comp f) := by
    refine ⟨(z : P), fun x => ?_⟩
    exact congrArg Subtype.val (hz x)
  obtain ⟨w, hw⟩ := hd p (V.subtype.comp b) hp (continuous_subtype_val.comp hb) hh
  intro y
  obtain ⟨c, hc⟩ := ((MulAut.conj w).surjective.comp hs) y
  have heq : (b c : P) = y := (hw c).symm.trans hc
  exact heq ▸ (b c).property

/-- Topological group conclusion from the torsor-class tests. The displayed
families of projections separate points, and the target family is directed
by refinement. For pro-two groups use the continuous finite two-group
quotients. Existence of a cofinal family and the torsor-class bijections
for the geometric specialization maps are inputs. -/
theorem specialization_equiv {I J : Type*} [Nonempty J] {U : I → Type*} {V : J → Type*}
    [∀ i, Group (U i)] [∀ i, TopologicalSpace (U i)]
    [∀ j, Group (V j)] [∀ j, TopologicalSpace (V j)] [∀ j, T2Space (V j)]
    [CompactSpace B] [T2Space C] (f : B →* C) (hf : Continuous f)
    (q : ∀ i, B →* U i) (hq : ∀ i, Continuous (q i))
    (hqsep : ∀ x y, (∀ i, q i x = q i y) → x = y) (heq : ∀ i, Extends f (U i))
    (p : ∀ j, C →* V j) (hp : ∀ j, Continuous (p j)) (hs : ∀ j, Function.Surjective (p j))
    (hpsep : ∀ x y, (∀ j, p j x = p j y) → x = y)
    (hdir : ∀ i j, ∃ k, ∀ x y, p k x = p k y → p i x = p i y ∧ p j x = p j y)
    (hep : ∀ j, Extends f ((p j).comp f).range) (hdp : ∀ j, Detects f (V j)) :
    ∃ e : B ≃* C, e.toMonoidHom = f ∧ Continuous e ∧ Continuous e.symm := by
  have hi : Function.Injective f := by
    intro x y h
    apply hqsep
    intro i
    obtain ⟨b, _, z, hz⟩ := heq i (q i) (hq i)
    apply (MulAut.conj z).injective
    rw [hz, hz, MonoidHom.comp_apply, MonoidHom.comp_apply, h]
  have ht : Function.Surjective f := by
    intro c
    let F (j : J) : Set B := {b | p j (f b) = p j c}
    have hd : Directed (· ⊇ ·) F := by
      intro i j
      obtain ⟨k, hk⟩ := hdir i j
      exact ⟨k, fun b hb => (hk (f b) c hb).1, fun b hb => (hk (f b) c hb).2⟩
    have hn (j : J) : (F j).Nonempty :=
      surjective_on_quotient f hf (p j) (hp j) (hs j) (hep j) (hdp j) (p j c)
    have hc (j : J) : IsClosed (F j) := isClosed_eq ((hp j).comp hf) continuous_const
    obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      F hd hn (fun j => (hc j).isCompact) hc
    exact ⟨b, hpsep _ _ (Set.mem_iInter.mp hb)⟩
  let e := MulEquiv.ofBijective f ⟨hi, ht⟩
  have he : Continuous e.toEquiv := hf
  exact ⟨e, rfl, hf, he.homeoOfEquivCompactToT2.symm.continuous⟩

end Specialization

/-! ## Density, inertia and transfer to the local model -/

section Inertia

variable {J H Q : Type*} [Group J] [Group H] [Group Q]

/-- A centralizer contains the entire span once it contains the generators. -/
theorem commutes_on_span (z : A) {s : Set A} (hs : ∀ x ∈ s, x * z = z * x)
    {x : A} (hx : x ∈ Submodule.span K s) : x * z = z * x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem dense_centralizer {B : Type*} (j : J →* A) (hj : Function.Injective j)
    (hc : Subgroup.center J = ⊥) (v : B → J)
    (hd : ∀ y, InClosure K (Set.range (fun b => j (v b))) (j y)) {z : J}
    (hz : ∀ b, v b * z = z * v b) : z = 1 := by
  have h : z ∈ Subgroup.center J := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply hj
    rw [map_mul, map_mul]
    refine commutes_on_span _ ?_ (closure_mem_span (hd y))
    rintro _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, hz]
  rw [hc] at h
  exact h

/-- The projection of the generic group to the model is `π`. On the
geometric subgroup it factors through `p` and the specialization arrow `e`.
Injectivity of the latter forces the kernel of `π` to act trivially on `p`. -/
theorem specialization_conjugation (π : Γ →* H) (p : N →* Q) (e : Q →* H)
    (he : Function.Injective e) (hπ : ∀ n : N, π n = e (p n)) {g : Γ}
    (hg : π g = 1) (n : N) : p (conj N g n) = p n := by
  apply he
  rw [← hπ, ← hπ, MulAut.conjNormal_apply, map_mul, map_mul, map_inv, hg]
  simp

/-- The kernel of the map to the model, hence in particular section inertia,
is killed by the arithmetic representation. The specialization arrow,
factorization on the geometric group and density are explicit hypotheses. -/
theorem kills_inertia (π : Γ →* H) (p : N →* Q) (e : Q →* H) (he : Function.Injective e)
    (hπ : ∀ n : N, π n = e (p n)) (ρ : Γ →* J) (ρ₀ : Q →* J)
    (hρ : ∀ n : N, ρ n = ρ₀ (p n)) (j : J →* A) (hj : Function.Injective j)
    (hc : Subgroup.center J = ⊥)
    (hd : ∀ y, InClosure K (Set.range (fun n : N => j (ρ n))) (j y)) :
    π.ker ≤ ρ.ker := by
  intro g hg
  change ρ g = 1
  refine dense_centralizer j hj hc (fun n : N => ρ n) hd ?_
  intro n
  have h : ρ (conj N g n : Γ) = ρ n := by
    rw [hρ, specialization_conjugation π p e he hπ hg, ← hρ]
  rw [MulAut.conjNormal_apply, map_mul, map_mul, map_inv] at h
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

/-- With an isomorphism on the generic geometric quotient, transfer agrees
on the entire generic group. Surjectivity of `p` lets us lift each model
element to the geometric group. The remaining factor is in `π.ker`. -/
theorem transfer_to_model (π : Γ →* H) (p : N →* Q) (hp : Function.Surjective p)
    (e : Q ≃* H) (hπ : ∀ n : N, π n = e (p n))
    (ρ : Γ →* J) (ρ₀ : Q →* J) (hρ : ∀ n : N, ρ n = ρ₀ (p n))
    (j : J →* A) (hj : Function.Injective j) (hc : Subgroup.center J = ⊥)
    (hd : ∀ y, InClosure K (Set.range (fun n : N => j (ρ n))) (j y)) :
    ρ = (ρ₀.comp e.symm.toMonoidHom).comp π := by
  have hker := kills_inertia π p e.toMonoidHom e.injective hπ ρ ρ₀ hρ j hj hc hd
  ext g
  obtain ⟨n, hn⟩ := hp (e.symm (π g))
  have he : π (n : Γ) = π g := by rw [hπ, hn, e.apply_symm_apply]
  have hm : g * (n : Γ)⁻¹ ∈ π.ker := by
    change π (g * (n : Γ)⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel]
  have h : ρ (g * (n : Γ)⁻¹) = 1 := hker hm
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  change ρ g = ρ₀ (e.symm (π g))
  rw [h, hρ, hn]

/-- Generic and special geometric images coincide when both maps to the
common quotient are surjective. This works without passing to finite images. -/
theorem same_geometric_image {B C : Type*} [Group B] [Group C]
    (p : B →* H) (q : C →* H) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (ρ : H →* J) : (ρ.comp p).range = (ρ.comp q).range := by
  ext y
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := hq (p b)
    exact ⟨c, congrArg ρ hc⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨b, hb⟩ := hp (q c)
    exact ⟨b, congrArg ρ hb⟩

omit [N.Normal] in
/-- With a finite discrete component group, the inner-action subgroup
is open, of finite index, and contains the geometric group. -/
theorem component_kernel {C : Type*} [Group C] [Finite C] [TopologicalSpace C]
    [DiscreteTopology C] [TopologicalSpace Γ] (components : Γ →* C)
    (hcont : Continuous components) (hgeom : ∀ n : N, components n = 1) :
    N ≤ components.ker ∧ components.ker.FiniteIndex ∧ IsOpen (components.ker : Set Γ) := by
  refine ⟨fun g hg => hgeom ⟨g, hg⟩, inferInstance, ?_⟩
  exact (isOpen_discrete ({1} : Set C)).preimage hcont

end Inertia

end
end ZilberPink.Arithmetic
