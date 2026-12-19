import ZilberPink.ATExponential
import ZilberPink.AKColumns
import ZilberPink.MLCoefficients

/-!
# The polynomial tangent space on the moving lattice

The saturated columns from the complex Lie algebra
work over every characteristic-zero field for the
same integral loop matrices. In a normed field one
can replace those matrices by a dense extension.
-/

namespace ZilberPink

open Set Arithmetic Coordinates

variable {r : ℕ}

theorem Arithmetic.tangent_iff_of_dense {K : Type*} [NontriviallyNormedField K]
    {S T : Set (Square K r)} (hs : S ⊆ T) (ht : T ⊆ closure S) (A : Square K r) :
    Tangent K T A ↔ Tangent K S A := by
  rw [tangent_iff_entries, tangent_iff_entries]
  constructor
  · intro h p hp
    have hc : Continuous (fun A : Square K r => MvPolynomial.eval (entries A) p) := by
      apply p.continuous_eval.comp
      exact continuous_pi fun i => (continuous_apply _).comp (continuous_apply _)
    exact h p fun B hb => closure_minimal hp (isClosed_eq hc continuous_const) (ht hb)
  · exact fun h p hp => h p (fun B hb => hp B (hs hb))

namespace Coordinates

theorem tangent_iff_lie_matrixClosure (Γ : Subgroup (RationalChange r)) (A : Mat r) :
    Tangent ℂ (RationalChange.l '' (Γ : Set (RationalChange r))) A ↔ A ∈ lie (matrixClosure Γ) := by
  apply tangent_iff_lie
  · exact ⟨1, Γ.one_mem, rfl⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact ⟨a * b, Γ.mul_mem ha hb, rfl⟩

private theorem cast_range {I K : Type*} [Field K] [CharZero K] (R : I → Square ℤ r) :
    castSet K (range fun j => (R j).map (Int.castRingHom ℚ)) =
      range (fun j => (R j).map (Int.castRingHom K)) := by
  rw [castSet, ← range_comp]
  congr 1
  ext j a b
  simp

namespace Variation

variable {X : Type} [TopologicalSpace X] {n t : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (z : X) (E : IntegralEmbedding (r * r) t) (hE : E.space = V.monodromySpace z)
    (R : V.monodromyGroup z → Square ℤ r) (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)

include hE hR

theorem monodromy_tangent_field (K : Type*) [Field K] [CharZero K] (A : Square K r) :
    Tangent K (range fun j => (R j).map (Int.castRingHom K)) A ↔
      entries A ∈ (E.entry.map (Int.castRingHom K)).mulVecLin.range := by
  rw [← cast_range R]
  refine tangent_iff_columns E ?_ A
  intro B
  have hc : range (fun j => (R j).map (Int.castRingHom ℂ)) = RationalChange.l '' V.monodromyGroup z := by
    ext T
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.val, j.property, (hR j).symm⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, he⟩, hR _⟩
  rw [cast_range R, hc, tangent_iff_lie_matrixClosure, hE]
  exact (EndHodge.pack_mem_lieSubspace (V.rational_algebraicMonodromy z)).symm

theorem monodromy_tangent_dense {K : Type*} [NontriviallyNormedField K] [CharZero K] {S : Set (Square K r)}
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ S)
    (hu : S ⊆ closure (range fun j => (R j).map (Int.castRingHom K))) (A : Square K r) :
    Tangent K S A ↔ entries A ∈ (E.entry.map (Int.castRingHom K)).mulVecLin.range :=
  (tangent_iff_of_dense hl hu A).trans (V.monodromy_tangent_field z E hE R hR K A)

end Variation
end Coordinates
end ZilberPink
