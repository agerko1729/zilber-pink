import ZilberPink.SectorJetGerm
import ZilberPink.ZLInput

/-!
# Tangent correction for sector measurements

Retain the separated base samples, moderate projected
directions and polynomial horizontal equations. The
germs will be required only at indices with an orbit
rank drop.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

structure SectorJetData (V : Variation M r) (L : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (Z : ℕ → Subvariety X) where
  k : ℕ
  dim : ∀ᶠ a in (L : Filter ℕ), (Order.height (Z a)).toNat = k
  m : ℕ
  b : ℕ
  s : ℕ
  x : ℕ → Vec m
  z : ℕ → Vec m
  v : ℕ → Matrix (Fin m) (Fin k) ℂ
  sample : Samples L u g x v
  close : ∀ i, Negligible L u g (fun a => x a i - z a i)
  gap : Gap L u g z
  j : Fin n
  idx : Fin n ↪ Fin m
  y : ℕ → X
  base : M.BaseSamples L u g j Z y
  coords : ∀ᶠ a in (L : Filter ℕ), M.chart j (y a) = x a ∘ idx
  B : ProjectiveModel.BaseLocus (M := M) L u j Z y
  N : Locus.MaximalSystem L u z
  P : ℕ → Matrix (Fin s) (Fin m) ℂ
  Q : ℕ → Matrix (Fin k) (Fin s) ℂ
  projection : ∀ i j, Moderate L u g (fun a => P a i j)
  inverse : ∀ i j, Moderate L u g (fun a => Q a i j)
  left : ∀ᶠ a in (L : Filter ℕ), Q a * (P a * v a) = 1
  A : ℕ → Matrix (Fin b) (Fin m) (JetRing m)
  low : LowMatrix L u A
  horizontal : ∀ᶠ a in (L : Filter ℕ), systemAt A x a * v a = 0
  S : Fin r × Fin r → MvPolynomial (Fin m) ℤ

namespace SectorJetData

variable {V} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X}
    (E : V.SectorJetData I u g Z) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)

def flag (a : ℕ) := frameValue E.S ∘ (E.N.chart a).c

def horizontalRows (a : ℕ) :=
  (systemAt E.A E.z a).mulVecLin.comp (fderiv ℂ (E.N.chart a).c 0).toLinearMap

def projectedRows (a : ℕ) := (E.P a).mulVecLin.comp (fderiv ℂ (E.N.chart a).c 0).toLinearMap

abbrev Germ (a : ℕ) :=
  Jets.SectorGerm V.weight V.label (E.flag a) (E.horizontalRows a) (E.projectedRows a)
    (V.data.a (E.B.Y a)) (sdim (E.B.Y a))

def Tested : Prop :=
  ∀ᶠ a in (I : Filter ℕ), V.data.a (Z a) < V.data.a (E.B.Y a) → ∃ J : E.Germ a, J.Tested

omit [IrreducibleSpace X] in
include hu in
theorem corrected :
    ∀ᶠ a in (I : Filter ℕ), ∃ v : Fin E.k → Vec (Locus.dimension E.N.s),
      LinearIndependent ℂ (fun i => E.projectedRows a (v i)) ∧ ∀ i, E.horizontalRows a (v i) = 0 := by
  obtain ⟨T,hT,_,hi⟩ := E.sample.correct hu E.close E.gap (E.N.low_rows hu.2 E.low)
    (E.N.sample_rows E.horizontal) E.projection E.inverse E.left
  filter_upwards [hi] with a hi
  let C := E.N.chart a
  have hz (i) : (systemAt (E.N.rows E.A) E.z a).mulVec ((T a).col i) = 0 :=
    congrArg (fun A : Matrix (Fin (E.m+E.b)) (Fin E.k) ℂ => A.col i) (hT a)
  have hw := fun i => E.N.kernel_rows (hz i)
  choose v hv using fun i => (C.tangent _).mpr (hw i).1
  have he : (fun i => E.projectedRows a (v i)) = (E.P a * T a).col :=
    funext fun i => congrArg (E.P a).mulVec (hv i)
  refine ⟨v,he.symm ▸ hi,fun i => ?_⟩
  exact (congrArg (systemAt E.A E.z a).mulVec (hv i)).trans (hw i).2

end SectorJetData
end
end ZilberPink.Coordinates.Variation
