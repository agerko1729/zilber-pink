import ZilberPink.ATLoop

/-!
# Realization on the Lie algebra from a character

The comparison hypotheses concern only the original matrices.
The Lie algebra and its integral columns are obtained from
the geometric variation before changing coefficient fields.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {hs : M.Smooth} {z : X} (D : V.MonodromySplit hs z)
    {K Γ : Type*} [Group Γ] {N : Subgroup Γ} [N.Normal]
    (R : V.monodromyGroup z → Square ℤ r) (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)

include hR

theorem movingData_field [Field K] [CharZero K] (σ : N →* Square K r)
    (he : range σ = range (fun j => (R j).map (Int.castRingHom K)))
    (hi : ∀ g a, (σ (conj N g a)).trace = (σ a).trace) : MovingData σ D.E := by
  refine ⟨?_, hi, fun A => ?_⟩
  · intro A hA ht
    rw [he] at hA
    apply V.integral_monodromy_trace_field hs z K R hR A hA
    intro j
    have hj : (R j).map (Int.castRingHom K) ∈ range σ := he.symm ▸ mem_range_self j
    obtain ⟨b, hb⟩ := hj
    change (A * (R j).map (Int.castRingHom K)).trace = 0
    rw [← hb, ht]
  rw [he, D.E.mem_range_asMatrix]
  exact V.monodromy_tangent_field z D.E D.monodromy R hR K A

theorem movingData_dense [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    (σ : N →* Square K r)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ)
    (hu : range σ ⊆ closure (range fun j => (R j).map (Int.castRingHom K)))
    (hi : ∀ g a, (σ (conj N g a)).trace = (σ a).trace) : MovingData σ D.E := by
  refine ⟨(V.integral_monodromy_trace_field hs z K R hR).of_dense hl hu, hi, fun A => ?_⟩
  rw [D.E.mem_range_asMatrix]
  exact V.monodromy_tangent_dense z D.E D.monodromy R hR hl hu A

end ZilberPink.Coordinates.Variation.MonodromySplit
