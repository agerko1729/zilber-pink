import ZilberPink.MASubsystem
import ZilberPink.MHConjugation
import ZilberPink.FMEquivalence

/-!
# Finite conjugacy orbits and subsystem monodromy

Finitely many column orbits control each loop on the
subsystem because the embedding is injective. Compactness
enters only in deducing period rank zero.
-/

namespace ZilberPink.Coordinates.Variation.Subsystem

open Set EndHodge

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {E : IntegralEmbedding (r * r) s} {U : Submodule ℂ (Mat r)}

theorem finite_monodromy_of_finite_orbits (D : V.endomorphisms.Subsystem E) (hE : E.space = subspace U)
    (h : ∀ T ∈ U, ((fun A : Mat r => A * T * A⁻¹) '' V.algebraicMonodromy z).Finite) :
    (D.variation.monodromyGroup z : Set (RationalChange s)).Finite := by
  let B := fun v : Vec s => unpack (E.A.mulVec v)
  have hB : Function.Injective B := (unpackEquiv r).injective.comp E.injective
  let L := fun (e : RationalChange s) (i : Fin s) => B (e.l.mulVec (Pi.single i 1))
  have hL : Function.Injective L := by
    intro e f he
    apply RationalChange.eq_of_left_eq
    ext i j
    have hv := hB (congrFun he j)
    simp only [Matrix.mulVec_single_one] at hv
    exact congrFun hv i
  let K := fun i : Fin s => (fun A : Mat r => A * B (Pi.single i 1) * A⁻¹) '' V.algebraicMonodromy z
  have hf (i : Fin s) : (K i).Finite := by
    apply h
    change E.A.mulVec (Pi.single i 1) ∈ subspace U
    rw [← hE]
    exact E.mem_space _
  apply ((Set.Finite.pi' hf).preimage hL.injOn).subset
  rintro _ ⟨γ, rfl⟩ i
  let e := V.transportChange γ
  refine ⟨e.l, mem_matrixClosure (V.monodromyGroup z) ⟨γ, rfl⟩, ?_⟩
  change e.l * _ * e.l⁻¹ = _
  rw [Matrix.inv_eq_right_inv e.lv]
  exact (D.end_transport γ (Pi.single i 1)).symm

variable [IrreducibleSpace X] {hs : M.Smooth}
    (D : (V.based hs z).endomorphisms.Subsystem E) (hE : E.space = subspace U)

include hE

theorem based_finite_monodromy_of_finite_orbits
    (h : ∀ T ∈ U, ((fun A : Mat r => A * T * A⁻¹) '' V.algebraicMonodromy z).Finite) :
    (D.variation.monodromyGroup z : Set (RationalChange s)).Finite :=
  D.finite_monodromy_of_finite_orbits hE (by rwa [based_algebraicMonodromy])

theorem period_zero_of_finite_orbits (hk : M.ClassicallyCompact)
    (h : ∀ T ∈ U, ((fun A : Mat r => A * T * A⁻¹) '' V.algebraicMonodromy z).Finite) :
    D.variation.data.p (whole X) = 0 :=
  D.variation.period_eq_zero_of_finite_monodromy hs hk (D.based_finite_monodromy_of_finite_orbits hE h)

theorem period_zero_of_commute (hk : M.ClassicallyCompact)
    (h : ∀ A ∈ lie (V.algebraicMonodromy z), ∀ T ∈ U, Commute A T) : D.variation.data.p (whole X) = 0 :=
  D.period_zero_of_finite_orbits hE hk (fun T ht => (V.rational_algebraicMonodromy z).finite_conjugate_orbit
    (fun A ha => h A ha T ht))

end ZilberPink.Coordinates.Variation.Subsystem
