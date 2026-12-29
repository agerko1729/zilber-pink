import ZilberPink.StalkVariation
import ZilberPink.IntegralLocalSystem
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Rational flat pairings on an integral local system

A flat pairing may be specified on all sections without a choice of basis.
On sufficiently small marked opens it has constant rational matrices.
-/

namespace ZilberPink.Coordinates.PureVariations

open Function Set Filter TopologicalSpace CategoryTheory Opposite LatticeSheaf
open scoped Topology TensorProduct
noncomputable section

variable {B : TopCat.{0}} {S : B.Presheaf AddCommGrpCat.{0}}
  {U V : Opens B} {x : B} {r : ℕ}

/-- Real structure on the complexification of a lattice. -/
def bar (S : B.Presheaf AddCommGrpCat.{0}) (x : B) :
    ComplexStalk S x →ₗ[ℤ] ComplexStalk S x :=
  TensorProduct.map (starRingEnd ℂ).toAddMonoidHom.toIntLinearMap LinearMap.id

theorem coords_bar (P : Marking S r U) (h : x ∈ U) (v : ComplexStalk S x) :
    P.complexCoordinates h (bar S x v) = star (P.complexCoordinates h v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, star_add, ha, hb]
  | tmul z a =>
    ext i
    change P.complexCoordinates h ((star z) ⊗ₜ[ℤ] a) i =
      star (P.complexCoordinates h (z ⊗ₜ[ℤ] a) i)
    simp [Marking.complexCoordinates_tmul, mul_comm]

abbrev Forms (S : B.Presheaf AddCommGrpCat.{0}) :=
  ∀ x : B, LinearMap.BilinForm ℂ (ComplexStalk S x)

/-- Rational on the lattice and locally constant on flat integral sections. -/
structure Flat (b : Forms S) : Prop where
  rational : ∀ x (s t : S.stalk x),
    ∃ q : ℚ, b x (1 ⊗ₜ[ℤ] s) (1 ⊗ₜ[ℤ] t) = (q : ℂ)
  parallel : ∀ (U : Opens B) (s t : S.obj (op U)) (x : B) (h : x ∈ U),
    ∀ᶠ y in 𝓝 x, ∀ h' : y ∈ U,
      b y (1 ⊗ₜ[ℤ] S.germ U y h' s) (1 ⊗ₜ[ℤ] S.germ U y h' t) =
      b x (1 ⊗ₜ[ℤ] S.germ U x h s) (1 ⊗ₜ[ℤ] S.germ U x h t)

def matrixForm (Q : Matrix (Fin r) (Fin r) ℚ) : LinearMap.BilinForm ℂ (Vec r) :=
  Matrix.toBilin' (Q.map (Rat.castHom ℂ))

theorem matrixForm_apply (Q : Matrix (Fin r) (Fin r) ℚ) (v u : Vec r) :
    matrixForm Q v u = pairing Q v u := by
  unfold matrixForm pairing
  rw [Matrix.toBilin'_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change v i * (Q i j : ℂ) * u j = _
    rw [mul_comm (v i)]

theorem matrixForm_single (Q : Matrix (Fin r) (Fin r) ℚ) (i j : Fin r) :
    matrixForm Q (Pi.single i 1) (Pi.single j 1) = (Q i j : ℂ) :=
  Matrix.toBilin'_single _ _ _

theorem matrixForm_separatingLeft (Q : Matrix (Fin r) (Fin r) ℚ) :
    (matrixForm Q).SeparatingLeft ↔ Q.det ≠ 0 := by
  rw [matrixForm, Matrix.separatingLeft_toBilin'_iff, Matrix.separatingLeft_iff_det_ne_zero,
    show (Q.map (Rat.castHom ℂ)).det = (Q.det : ℂ) from ((Rat.castHom ℂ).map_det Q).symm]
  exact Rat.cast_ne_zero

theorem coords_one (P : Marking S r U) (h : x ∈ U) (v : Fiber r) :
    P.complexCoordinates h (1 ⊗ₜ[ℤ] P.fiber h v) = fun i => (v i : ℂ) := by
  ext i
  simp [Marking.complexCoordinates_tmul]

theorem coords_single (P : Marking S r U) (h : x ∈ U) (i : Fin r) :
    P.complexCoordinates h (1 ⊗ₜ[ℤ] P.fiber h (Pi.single i 1)) = Pi.single i 1 := by
  rw [coords_one]
  ext j
  simp [Pi.single_apply]

def Represents (b : Forms S) (P : Marking S r U) (h : x ∈ U)
    (Q : Matrix (Fin r) (Fin r) ℚ) : Prop :=
  ∀ v u, matrixForm Q (P.complexCoordinates h v) (P.complexCoordinates h u) = b x v u

theorem represents_iff (b : Forms S) (P : Marking S r U) (h : x ∈ U)
    (Q : Matrix (Fin r) (Fin r) ℚ) :
    Represents b P h Q ↔ ∀ i j, b x (1 ⊗ₜ[ℤ] P.fiber h (Pi.single i 1))
      (1 ⊗ₜ[ℤ] P.fiber h (Pi.single j 1)) = (Q i j : ℂ) := by
  let e := P.complexCoordinates h
  constructor
  · intro hb i j
    rw [← hb, coords_single, coords_single, matrixForm_single]
  intro hb
  let c := (b x).comp e.symm.toLinearMap e.symm.toLinearMap
  have he (i : Fin r) : e.symm (Pi.single i 1) = 1 ⊗ₜ[ℤ] P.fiber h (Pi.single i 1) :=
    e.symm_apply_eq.mpr (coords_single P h i).symm
  have hc : c = matrixForm Q := by
    apply LinearMap.BilinForm.toMatrix'.injective
    ext i j
    rw [LinearMap.BilinForm.toMatrix'_apply, LinearMap.BilinForm.toMatrix'_apply, matrixForm_single]
    change b x (e.symm (Pi.single i 1)) (e.symm (Pi.single j 1)) = _
    rw [he, he, hb]
  intro v u
  rw [← hc]
  change b x (e.symm (e v)) (e.symm (e u)) = _
  simp

theorem Flat.near {b : Forms S} (hb : Flat b) (P : Marking S r U) (h : x ∈ U) :
    ∃ Q, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, Represents b P hy Q := by
  choose Q hQ using fun i j : Fin r => hb.rational x (P.fiber h (Pi.single i 1))
    (P.fiber h (Pi.single j 1))
  refine ⟨Q, ?_⟩
  have hp (i j : Fin r) := hb.parallel U (P.basisSections (Pi.single i 1))
    (P.basisSections (Pi.single j 1)) x h
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hp i)] with y he hy
  exact (represents_iff b P hy Q).mpr fun i j => (he i j hy).trans (hQ i j)


theorem flat_of_local {b : Forms S}
    (h : ∀ x : B, ∃ (U : Opens B) (_ : x ∈ U) (r : ℕ) (P : Marking S r U)
      (Q : Matrix (Fin r) (Fin r) ℚ), ∀ (y : B) (hy : y ∈ U), Represents b P hy Q) :
    Flat b where
  rational x s t := by
    obtain ⟨U, hx, r, P, Q, hQ⟩ := h x
    obtain ⟨v, rfl⟩ := (P.fiber hx).surjective s
    obtain ⟨u, rfl⟩ := (P.fiber hx).surjective t
    refine ⟨∑ i, ∑ j, Q i j * (v i : ℚ) * (u j : ℚ), ?_⟩
    rw [← hQ x hx, coords_one, coords_one, matrixForm_apply]
    simp [pairing]
  parallel V s t x hx := by
    obtain ⟨U, hx', r, P, Q, hQ⟩ := h x
    filter_upwards [U.isOpen.mem_nhds hx', P.locally_constant hx' hx s,
      P.locally_constant hx' hx t] with y hy hs ht hv
    rw [← hQ y hy, ← hQ x hx']
    have he (u : S.obj (op V)) (hu : (P.fiber hy).symm (S.germ V y hv u) =
        (P.fiber hx').symm (S.germ V x hx u)) :
        P.complexCoordinates hy (1 ⊗ₜ[ℤ] S.germ V y hv u) =
        P.complexCoordinates hx' (1 ⊗ₜ[ℤ] S.germ V x hx u) := by
      ext i
      rw [Marking.complexCoordinates_tmul, Marking.complexCoordinates_tmul, hu]
    rw [he s (hs hy hv), he t (ht hy hv)]

/-- Restriction to a smaller open preserves the coordinates of each stalk. -/
def restrictMarking (P : Marking S r U) (k : V ≤ U) : Marking S r V where
  basisSections := (S.map (homOfLE k).op).hom.comp P.basisSections
  bijective x hx := by
    have he := fun v => S.germ_res_apply (homOfLE k) x hx (P.basisSections v)
    change Bijective (fun v => S.germ V x hx (S.map (homOfLE k).op (P.basisSections v)))
    rw [funext he]
    exact P.bijective x (k hx)

theorem coords_restrict (P : Marking S r U) (k : V ≤ U) (h : x ∈ V) :
    (restrictMarking P k).complexCoordinates h = P.complexCoordinates (k h) := by
  have he : (restrictMarking P k).fiber h = P.fiber (k h) :=
    LinearEquiv.ext fun v => S.germ_res_apply (homOfLE k) x h (P.basisSections v)
  unfold Marking.complexCoordinates Marking.integralBasis
  rw [he]

theorem marking_rank (P : Marking S r U) (h : x ∈ U) :
    Module.finrank ℂ (ComplexStalk S x) = r := by
  rw [(P.complexCoordinates h).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- No global rank is needed for a finite free local system on a connected space. -/
theorem rank_constant [PreconnectedSpace B]
    (h : ∀ x : B, ∃ (r : ℕ) (U : Opens B), x ∈ U ∧ Nonempty (Marking S r U)) (x y : B) :
    Module.finrank ℂ (ComplexStalk S x) = Module.finrank ℂ (ComplexStalk S y) := by
  have hl : IsLocallyConstant (fun t => Module.finrank ℂ (ComplexStalk S t)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    obtain ⟨r, U, ht, ⟨P⟩⟩ := h t
    filter_upwards [U.isOpen.mem_nhds ht] with z hz
    exact (marking_rank P hz).trans (marking_rank P ht).symm
  exact hl.apply_eq_of_preconnectedSpace x y

end
end ZilberPink.Coordinates.PureVariations
