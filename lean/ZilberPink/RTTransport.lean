import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Separation.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Flat extension on the fundamental groupoid

In chosen coordinates on the fibers, flat parallel transport
is an action of the fundamental groupoid. An intertwiner
of the based representations extends uniquely to all paths.
The extension preserves a real structure when both transports
and the initial intertwiner do. Equality of determinant
transports propagates the initial determinant.
-/

/-!
## Comparing extensions of an irreducible representation

Conjugate the second extension back to the coordinates of
the first. Their ratio centralizes the restricted action,
so it is scalar. When the determinants agree, the scalar
is a root of unity.
-/

namespace ZilberPink.Arithmetic

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ σ : Representation K G V) (B : V ≃ₗ[K] V) (g : G)

/-- The ratio in the coordinates of the untwisted system. -/
def twistRatio : Module.End K V :=
  B.symm.toLinearMap * σ g * B.toLinearMap * ρ g⁻¹

theorem twistRatio_eq_one_iff :
    twistRatio ρ σ B g = 1 ↔ ∀ v, B (ρ g v) = σ g (B v) := by
  constructor
  · intro h v
    have he := LinearMap.congr_fun h (ρ g v)
    change B.symm (σ g (B (ρ g⁻¹ (ρ g v)))) = ρ g v at he
    rw [← Module.End.mul_apply (ρ g⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at he
    exact (B.symm_apply_eq.mp he).symm
  · intro h
    refine LinearMap.ext fun v => ?_
    change B.symm (σ g (B (ρ g⁻¹ v))) = v
    rw [← h, LinearEquiv.symm_apply_apply, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Module.End.one_apply]

theorem twistRatio_det (h : (σ g).det = (ρ g).det) :
    (twistRatio ρ σ B g).det = 1 := by
  have he : (B.symm.toLinearMap * σ g * B.toLinearMap).det = (σ g).det :=
    LinearMap.det_conj (σ g) B.symm
  rw [twistRatio, map_mul, he, h, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]

variable (N : Subgroup G) [hN : N.Normal]

theorem twistRatio_commute (h : ∀ u ∈ N, ∀ v, B (ρ u v) = σ u (B v))
    {u : G} (hu : u ∈ N) : Commute (twistRatio ρ σ B g) (ρ u) := by
  let w := g⁻¹ * u * g
  have hw : w ∈ N := hN.conj_mem' u hu g
  have hl : ρ g⁻¹ * ρ u = ρ w * ρ g⁻¹ := by
    rw [← map_mul, ← map_mul, show w * g⁻¹ = g⁻¹ * u from mul_inv_cancel_right _ _]
  have hr : σ g * σ w = σ u * σ g := by
    rw [← map_mul, ← map_mul, show g * w = u * g by simp [w, mul_assoc]]
  have hm : B.toLinearMap * ρ w = σ w * B.toLinearMap := LinearMap.ext (h w hw)
  have hb : B.symm.toLinearMap * σ u = ρ u * B.symm.toLinearMap := by
    refine LinearMap.ext fun v => B.injective ?_
    change B (B.symm (σ u v)) = B (ρ u (B.symm v))
    rw [h u hu, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  change twistRatio ρ σ B g * ρ u = ρ u * twistRatio ρ σ B g
  simp only [twistRatio, mul_assoc]
  rw [hl, ← mul_assoc B.toLinearMap, hm, mul_assoc, ← mul_assoc (σ g), hr, mul_assoc,
    ← mul_assoc B.symm.toLinearMap, hb, mul_assoc]

variable [IsAlgClosed K] [FiniteDimensional K V] [Representation.IsIrreducible (ρ.comp N.subtype)]

theorem twistRatio_scalar (h : ∀ u ∈ N, ∀ v, B (ρ u v) = σ u (B v))
    (hd : (σ g).det = (ρ g).det) :
    ∃ c : K, c ^ Module.finrank K V = 1 ∧ twistRatio ρ σ B g = c • 1 := by
  let R := ρ.comp N.subtype
  let f : Representation.IntertwiningMap R R :=
    ⟨twistRatio ρ σ B g, fun u => (twistRatio_commute ρ σ B g N h u.property).eq⟩
  obtain ⟨c, hc⟩ := Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 f
  have he : twistRatio ρ σ B g = c • 1 := congrArg Representation.IntertwiningMap.toLinearMap hc.symm
  have ht := twistRatio_det ρ σ B g hd
  rw [he, LinearMap.det_smul, map_one, mul_one] at ht
  exact ⟨c, ht, he⟩

end ZilberPink.Arithmetic

/-!
## Extension of an intertwiner for rotated monodromy

The finite scalar ambiguity over an irreducible normal
subgroup disappears on a connected parameter space when
the ratios vary continuously and agree at one parameter.
-/

namespace ZilberPink.Arithmetic

open Set

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (N : Subgroup G) [N.Normal]
    [Representation.IsIrreducible (ρ.comp N.subtype)]

theorem intertwines_of_normal_twist {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (σ : A → Representation ℂ G V) (B : A → V ≃ₗ[ℂ] V) (a₀ : A)
    (hN : ∀ a u, u ∈ N → ∀ v, B a (ρ u v) = σ a u (B a v))
    (hd : ∀ a g, (σ a g).det = (ρ g).det)
    (hc : ∀ g v, Continuous (fun a => twistRatio ρ (σ a) (B a) g v))
    (h₀ : ∀ g v, B a₀ (ρ g v) = σ a₀ g (B a₀ v)) :
    ∀ a g v, B a (ρ g v) = σ a g (B a v) := by
  classical
  nontriviality V
  have hn : 0 < Module.finrank ℂ V := Module.finrank_pos
  intro a g
  apply (twistRatio_eq_one_iff ρ (σ a) (B a) g).mp
  have he := (twistRatio_eq_one_iff ρ (σ a₀) (B a₀) g).mpr (h₀ g)
  rw [← he]
  refine LinearMap.ext fun v => ?_
  let f := fun t => twistRatio ρ (σ t) (B t) g v
  have hf : (range f).Finite := by
    let L := Polynomial.nthRootsFinset (Module.finrank ℂ V) (1 : ℂ)
    refine (L.finite_toSet.image (fun c => c • v)).subset ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, hu, hr⟩ := twistRatio_scalar ρ (σ t) (B t) g N (hN t) (hd t g)
    exact ⟨c, (Polynomial.mem_nthRootsFinset hn 1).mpr hu, (LinearMap.congr_fun hr v).symm⟩
  by_contra h
  exact (isPreconnected_range (hc g v)).infinite_of_nontrivial
    ⟨_, mem_range_self a, _, mem_range_self a₀, h⟩ hf

/-- The circle family starts at the original connection with
the identity as intertwiner. -/
theorem intertwines_of_circle_twist (σ : Circle → Representation ℂ G V) (B : Circle → V ≃ₗ[ℂ] V)
    (hN : ∀ a u, u ∈ N → ∀ v, B a (ρ u v) = σ a u (B a v))
    (hd : ∀ a g, (σ a g).det = (ρ g).det)
    (hc : ∀ g v, Continuous (fun a => twistRatio ρ (σ a) (B a) g v))
    (hσ : σ 1 = ρ) (hB : B 1 = LinearEquiv.refl ℂ V) :
    ∀ a g v, B a (ρ g v) = σ a g (B a v) :=
  intertwines_of_normal_twist ρ N σ B 1 hN hd hc (by simp only [hB, hσ, LinearEquiv.refl_apply, implies_true])

end ZilberPink.Arithmetic

/-! ## Transport along paths -/

namespace ZilberPink.Arithmetic

/-- Parallel transport along homotopy classes of paths,
expressed in fiber coordinates. -/
structure ComplexTransport (X V : Type*) [TopologicalSpace X] [AddCommGroup V] [Module ℂ V] where
  along : ∀ {x y : X}, Path.Homotopic.Quotient x y → V ≃ₗ[ℂ] V
  refl : ∀ x, along (.refl x) = 1
  trans : ∀ {x y z : X} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
    along (p.trans q) = along q * along p

namespace ComplexTransport

variable {X V : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℂ V]
    (P Q : ComplexTransport X V) (z : X)

theorem symm {x y : X} (p : Path.Homotopic.Quotient x y) : P.along p.symm = (P.along p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← P.trans, Path.Homotopic.Quotient.trans_symm, P.refl]

noncomputable def monodromy : Representation ℂ (FundamentalGroup X z) V where
  toFun g := (P.along g.toPath).toLinearMap
  map_one' := congrArg LinearEquiv.toLinearMap (P.refl z)
  map_mul' g h := congrArg LinearEquiv.toLinearMap (P.trans h.toPath g.toPath)

/-- Naturality with respect to all path transports. -/
def Flat (F : X → V ≃ₗ[ℂ] V) : Prop :=
  ∀ {x y : X} (p : Path.Homotopic.Quotient x y), F y * P.along p = Q.along p * F x

variable [PathConnectedSpace X]

theorem existsUnique_flat (B : V ≃ₗ[ℂ] V)
    (h : ∀ g v, B (P.monodromy z g v) = Q.monodromy z g (B v)) :
    ∃! F : X → V ≃ₗ[ℂ] V, F z = B ∧ P.Flat Q F := by
  let p := fun x => Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z x)
  let F := fun x => Q.along (p x) * B * (P.along (p x))⁻¹
  have he (γ : Path.Homotopic.Quotient z z) : B * P.along γ = Q.along γ * B :=
    LinearEquiv.ext (h (.fromPath γ))
  have hz : F z = B := by
    dsimp only [F]
    rw [← he, mul_inv_cancel_right]
  refine ⟨F, ⟨hz, fun {x y} γ => ?_⟩, ?_⟩
  · have ht := he ((p x).trans (γ.trans (p y).symm))
    simp only [trans, symm] at ht
    have hh := congrArg (fun u => Q.along (p y) * u * (P.along (p x))⁻¹) ht
    simpa only [F, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hh
  rintro G ⟨hg, hh⟩
  funext x
  simpa only [F, hg, mul_inv_cancel_right] using congrArg (· * (P.along (p x))⁻¹) (hh (p x))

variable {P Q} {F : X → V ≃ₗ[ℂ] V}

theorem Flat.det_eq (h : P.Flat Q F)
    (hd : ∀ {x y} (p : Path.Homotopic.Quotient x y), (P.along p).det = (Q.along p).det) (x : X) :
    (F x).det = (F z).det := by
  let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z x)
  have he := congrArg LinearEquiv.det (h p)
  rw [map_mul, map_mul, hd, mul_comm ((Q.along p).det)] at he
  exact mul_right_cancel he

/-- Specialize `j` to complex conjugation in real coordinates. -/
theorem Flat.commutes (h : P.Flat Q F) (j : X → V → V)
    (hp : ∀ {x y} (p : Path.Homotopic.Quotient x y) v, P.along p (j x v) = j y (P.along p v))
    (hq : ∀ {x y} (p : Path.Homotopic.Quotient x y) v, Q.along p (j x v) = j y (Q.along p v))
    (hz : ∀ v, F z (j z v) = j z (F z v)) (x : X) (v : V) : F x (j x v) = j x (F x v) := by
  let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z x)
  have he (w : V) : F x (P.along p w) = Q.along p (F z w) := DFunLike.congr_fun (h p) w
  obtain ⟨w, rfl⟩ := (P.along p).surjective v
  rw [← hp, he, he, hz, hq]

end ComplexTransport
end ZilberPink.Arithmetic
