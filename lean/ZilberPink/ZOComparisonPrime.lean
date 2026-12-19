import ZilberPink.ZOResidue
import ZilberPink.ZOLifts
import ZilberPink.ZOData

/-!
# Comparing on the Zariski tangent space of the residue locus

The Lie comparisons in the ordinary and finite-precision
arguments can be stated on the actual affine prime of the
lifted tuple. They require only one inclusion.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial

/-- The tangent space calculated using the whole prime ideal. -/
noncomputable def zariskiTangent {m : ℕ} (P : Spec m) (x : Vec m) : Submodule ℂ (Vec m) :=
  ⨅ q ∈ P.asIdeal, (fderiv ℂ (fun w => eval w q) x).ker

theorem mem_zariskiTangent {m : ℕ} (P : Spec m) (x v : Vec m) :
    v ∈ zariskiTangent P x ↔ ∀ q ∈ P.asIdeal, fderiv ℂ (fun w => eval w q) x v = 0 := by
  simp only [zariskiTangent,Submodule.mem_iInf,LinearMap.mem_ker]
  rfl

end ZilberPink.PrimeChart

namespace ZilberPink.Coordinates.Variation.FrameChart

open Filter Precision PrimeChart

variable {X : Type} [TopologicalSpace X] {n r m : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {p : Vec m} {F : V.FrameChart p}

private theorem lie_bound_iff {s : Finset (Fin m)} {q : Separation.PolyField m} {x : Vec m} {P : Spec m}
    (A : Set (Mat r)) (θ : Vec m → Mat r)
    (h : ∀ v, (Locus.atPoint q x).mulVec v ∈ Locus.free s ↔
      ∀ f ∈ P.asIdeal, fderiv ℂ (fun w => MvPolynomial.eval w f) x v = 0) :
    (∀ T ∈ A, ∃ v, (Locus.atPoint q x).mulVec v ∈ Locus.free s ∧ derivativeAt θ x v = T) ↔
      A ⊆ ((zariskiTangent P x).map (derivativeAt θ x) : Set (Mat r)) := by
  constructor
  · intro hl T hT
    obtain ⟨v,hv,he⟩ := hl T hT
    exact ⟨v,(mem_zariskiTangent _ _ _).mpr ((h _).mp hv),he⟩
  intro hl T hT
  obtain ⟨v,hv,he⟩ := hl hT
  exact ⟨v,(h _).mpr ((mem_zariskiTangent _ _ _).mp hv),he⟩

theorem NearGraph.lieBound_iff_prime (e : F.NearGraph) (N : e.System) (B : e.Base) :
    e.LieBound N B ↔ ∀ᶠ a in (e.L : Filter ℕ), lie (V.germGroup (B.Y a) F.i (e.y a)) ⊆
      ((zariskiTangent (N.prime a) (e.z a)).map (derivativeAt F.θ (e.z a)) : Set (Mat r)) :=
  eventually_congr (N.prime_tangent.mono fun _ h => lie_bound_iff _ _ h)

theorem germLieBound_iff_prime {L : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec m}
    (N : Locus.MaximalSystem L u z) (F : ∀ a, V.FrameChart (z a)) (Y : ℕ → Subvariety X) :
    (∀ᶠ a in (L : Filter ℕ), (F a).GermLieBound N.s (N.p a) (Y a)) ↔
      ∀ᶠ a in (L : Filter ℕ), lie (V.germGroup (Y a) (F a).i ((F a).base 0)) ⊆
        ((zariskiTangent (N.prime a) (z a)).map (derivativeAt (F a).θ (z a)) : Set (Mat r)) :=
  eventually_congr (N.prime_tangent.mono fun _ h => lie_bound_iff _ _ h)

end ZilberPink.Coordinates.Variation.FrameChart
