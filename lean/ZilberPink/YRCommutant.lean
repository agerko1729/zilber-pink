import ZilberPink.YRDiagram
import ZilberPink.YRSquare
import ZilberPink.IntegralSpan

/-!
# Finitely many integral reference actions

It suffices to compare the two reference maps on an
integral list spanning the loop commutant over the
complex numbers. The list is fixed before choosing
the coefficient blocks or the comparison maps.
-/

/-!
## Comparing two identifications of a paired diagram

The target needs only the three arrows of the paired diagram.
The additional quotient by the meridian spaces is used on the
source side alone.
-/

namespace ZilberPink.PairedFlags.Diagram

variable {K E Z Y T L L₀ : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup Z] [Module K Z] [AddCommGroup Y] [Module K Y] [AddCommGroup T] [Module K T]
    [AddCommGroup L] [Module K L] [AddCommGroup L₀] [Module K L₀]
    (G : Diagram K E Z Y T L L₀)

structure Iso (t : E →ₗ[K] Y) (s : T →ₗ[K] Y) (p : T →ₗ[K] L × L₀)
    (D : L ≃ₗ[K] L) (D₀ : L₀ ≃ₗ[K] L₀) where
  top : E ≃ₗ[K] E
  middle : Y ≃ₗ[K] Y
  sub : T ≃ₗ[K] T
  quotient : ∀ x, t (top x) = middle (G.q (G.π x))
  inclusion : ∀ y, s (sub y) = middle (G.j y)
  pair : ∀ y, p (sub y) = (D (G.pair y).1, D₀ (G.pair y).2)

variable {G} {t : E →ₗ[K] Y} {s : T →ₗ[K] Y} {p : T →ₗ[K] L × L₀}
    {D₁ D₂ : L ≃ₗ[K] L} {B₁ B₂ : L₀ ≃ₗ[K] L₀}

def Iso.ratio (A : G.Iso t s p D₁ B₁) (C : G.Iso t s p D₂ B₂) :
    G.Operator (D₁.trans D₂.symm).toLinearMap (B₁.trans B₂.symm).toLinearMap where
  top := (A.top.trans C.top.symm).toLinearMap
  middle := (A.middle.trans C.middle.symm).toLinearMap
  sub := (A.sub.trans C.sub.symm).toLinearMap
  quotient x := by
    apply C.middle.injective
    change C.middle (G.q (G.π (C.top.symm (A.top x)))) = C.middle (C.middle.symm (A.middle (G.q (G.π x))))
    rw [← C.quotient, C.top.apply_symm_apply, A.quotient, C.middle.apply_symm_apply]
  inclusion y := by
    apply C.middle.injective
    change C.middle (G.j (C.sub.symm (A.sub y))) = C.middle (C.middle.symm (A.middle (G.j y)))
    rw [← C.inclusion, C.sub.apply_symm_apply, A.inclusion, C.middle.apply_symm_apply]
  pair y := by
    change G.pair (C.sub.symm (A.sub y)) = (D₂.symm (D₁ (G.pair y).1), B₂.symm (B₁ (G.pair y).2))
    have h := C.pair (C.sub.symm (A.sub y))
    rw [C.sub.apply_symm_apply, A.pair] at h
    exact Prod.ext (D₂.eq_symm_apply.mpr (congrArg Prod.fst h.symm))
      (B₂.eq_symm_apply.mpr (congrArg Prod.snd h.symm))

end ZilberPink.PairedFlags.Diagram

/-!
## Uniqueness of the varying map for the Betti square

Two flat identifications have the same images of the upper
flags locally. Their reference maps take each projected seed
to the same vector. These conditions force their maps of the
varying square to agree.
-/

namespace ZilberPink.PairedFlags.SuspensionBlock

open Coordinates Filter Set
open scoped Topology

variable {s : ℕ} {U : Submodule ℂ (Vec s)} {b : Vec s}
    (G : SuspensionBlock s U b)

structure IsoPair (D₁ D₂ B₁ B₂ : Vec s ≃ₗ[ℂ] Vec s) where
  upper : Vec G.m →ₗ[ℂ] Vec G.k
  inclusion : Vec G.l →ₗ[ℂ] Vec G.k
  pair : Vec G.l →ₗ[ℂ] Vec s × Vec s
  first : G.diagram.Iso upper inclusion pair D₁ B₁
  second : G.diagram.Iso upper inclusion pair D₂ B₂
  flags : ∃ x, ∀ᶠ t in 𝓝 x, ∀ p,
    first.top '' step G.parameter.label (G.parameter.frame t) p =
    second.top '' step G.parameter.label (G.parameter.frame t) p

variable {G} {D₁ D₂ B₁ B₂ : Vec s ≃ₗ[ℂ] Vec s} (A : G.IsoPair D₁ D₂ B₁ B₂)

theorem IsoPair.ratio_preserves : ∃ x, G.parameter.Preserves (A.first.ratio A.second).top x := by
  obtain ⟨x,hx⟩ := A.flags
  refine ⟨x,hx.mono fun y hy p v hv => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  change A.second.top.symm (A.first.top v) ∈ step G.parameter.label (G.parameter.frame y) p
  have h : A.first.top v ∈ A.second.top '' step G.parameter.label (G.parameter.frame y) p := by
    rw [← hy]
    exact ⟨v,hv,rfl⟩
  obtain ⟨w,hw,he⟩ := h
  rwa [← he, A.second.top.symm_apply_apply]

include A in
theorem IsoPair.agree (hb : b ≠ 0) (he : B₁ b = B₂ b) {v : Vec s} (hv : v ∈ U) : D₁ v = D₂ v := by
  obtain ⟨x,hx⟩ := A.ratio_preserves
  have h₀ : (B₁.trans B₂.symm).toLinearMap b = b := by
    change B₂.symm (B₁ b) = b
    rw [he, B₂.symm_apply_apply]
  have h := G.fixes (A.first.ratio A.second) hx hb h₀ hv
  exact D₂.symm_apply_eq.mp h

end ZilberPink.PairedFlags.SuspensionBlock

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set PairedFlags

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs)

theorem paired_flag_uniqueness {I : Type*} (P : I → Module.End ℂ (Vec B.s))
    (hspan : (⨆ i, (P i).range) = ⊤) (hp : ∀ i, B.CommutesLoops (P i))
    (C : ∀ i, P i ≠ 0 → SuspensionBlock B.s (P i).range (P i B.seed))
    {D₁ D₂ B₁ B₂ : Vec B.s ≃ₗ[ℂ] Vec B.s} (h₀ : B₁ B.seed = B₂ B.seed)
    (hcoeff : ∀ i, ∃ Q : Module.End ℂ (Vec B.s),
      (∀ v, B₁ (P i v) = Q (B₁ v)) ∧ (∀ v, B₂ (P i v) = Q (B₂ v)))
    (A : ∀ i h, (C i h).IsoPair D₁ D₂ B₁ B₂) : D₁ = D₂ := by
  have hi : (⨆ i, (P i).range) ≤ (D₁.toLinearMap - D₂.toLinearMap).ker := by
    refine iSup_le fun i => ?_
    by_cases he : P i = 0
    · rw [he, LinearMap.range_zero]
      exact bot_le
    obtain ⟨Q,h₁,h₂⟩ := hcoeff i
    have h : B₁ (P i B.seed) = B₂ (P i B.seed) := by rw [h₁,h₂,h₀]
    intro v hv
    change D₁ v - D₂ v = 0
    exact sub_eq_zero.mpr ((A i he).agree (B.nonzero_seed_component (hp i) he) h hv)
  rw [hspan] at hi
  apply LinearEquiv.ext
  intro v
  exact sub_eq_zero.mp (hi (Submodule.mem_top : v ∈ ⊤))

end ZilberPink.Coordinates.Variation.SquareSpan

/-! ## The commutant and uniqueness -/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set PairedFlags

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs)

def commutantSpace : Submodule ℂ (Mat B.s) where
  carrier := {T | B.Intertwines T}
  zero_mem' := fun _ => Commute.zero_left _
  add_mem' hx hy := fun γ => (hx γ).add_left (hy γ)
  smul_mem' a _ hx := fun γ => (hx γ).smul_left a

theorem commutantSpace_basis : ∃ k, ∃ S : Fin k → Mat B.s, LinearIndependent ℂ S ∧
    Submodule.span ℂ (range S) = B.commutantSpace ∧ ∀ i, FixedSpan.Integral (S i) := by
  refine FixedSpan.integral_basis B.commutantSpace fun σ T hT γ => ?_
  have h := congrArg (fun A : Mat B.s => A.map σ) (hT γ).eq
  simpa only [Matrix.map_mul, RationalChange.map_l_aut] using h

theorem matrix_mem_commutantSpace {P : Module.End ℂ (Vec B.s)} (hp : B.CommutesLoops P) :
    LinearMap.toMatrix' P ∈ B.commutantSpace := by
  intro γ
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  exact hp γ v

theorem paired_uniqueness_of_basis {k : ℕ} (S : Fin k → Mat B.s)
    (hS : Submodule.span ℂ (range S) = B.commutantSpace)
    {I : Type*} (P : I → Module.End ℂ (Vec B.s))
    (hspan : (⨆ i, (P i).range) = ⊤) (hp : ∀ i, B.CommutesLoops (P i))
    (C : ∀ i, P i ≠ 0 → SuspensionBlock B.s (P i).range (P i B.seed))
    {D₁ D₂ B₁ B₂ : Vec B.s ≃ₗ[ℂ] Vec B.s} (h₀ : B₁ B.seed = B₂ B.seed)
    (hcoeff : ∀ i, B₁.conj (S i).mulVecLin = B₂.conj (S i).mulVecLin)
    (A : ∀ i h, (C i h).IsoPair D₁ D₂ B₁ B₂) : D₁ = D₂ := by
  let L : Mat B.s →ₗ[ℂ] Module.End ℂ (Vec B.s) := (B₁.conj.toLinearMap - B₂.conj.toLinearMap).comp Matrix.toLinAlgEquiv'.toLinearEquiv.toLinearMap
  have hj : B.commutantSpace ≤ L.ker := by
    rw [← hS]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact sub_eq_zero.mpr (hcoeff i)
  refine B.paired_flag_uniqueness P hspan hp C h₀ ?_ A
  intro i
  have he := hj (B.matrix_mem_commutantSpace (hp i))
  change B₁.conj (Matrix.toLin' (LinearMap.toMatrix' (P i))) -
    B₂.conj (Matrix.toLin' (LinearMap.toMatrix' (P i))) = 0 at he
  rw [Matrix.toLin'_toMatrix', sub_eq_zero] at he
  refine ⟨B₂.conj (P i), ?_, fun v => show B₂ (P i v) = B₂.conj (P i) (B₂ v) by
    change B₂ (P i v) = B₂ (P i (B₂.symm (B₂ v)))
    rw [B₂.symm_apply_apply]⟩
  rw [← he]
  intro v
  change B₁ (P i v) = B₁ (P i (B₁.symm (B₁ v)))
  rw [B₁.symm_apply_apply]

end ZilberPink.Coordinates.Variation.SquareSpan
