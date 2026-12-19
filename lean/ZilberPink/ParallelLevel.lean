import ZilberPink.ParallelDefined
import ZilberPink.ParallelConstants
import ZilberPink.ParallelKernel

/-!
# Uniform degree of every finite representation on a moving parallel slice

The degree is linear in the degree of the input field containing
the marked chart coordinates. The exponent is independent of
the offset, the point and the finite representation.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} (D : F.ParallelField A)
    (a : A.offsets)
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

variable {J : CoeffField}

theorem offset_mem (hE : D.E ≤ J) (z : Vec (n+1)) (hz : ∀ i, z i ∈ J) (i : Fin d) : F.offsetMap A z i ∈ J := by
  rw [offsetMap,eval_eq]
  exact J.sum_mem fun e _ => J.mul_mem (hE (D.shift _ _)) (J.prod_mem fun i _ => J.toSubfield.pow_mem (hz i) (e i))

variable [IrreducibleSpace X]

theorem level_bound :
    ∃ t : ℕ, ∀ (a : A.offsets) (hG : (F.curve (A.line a)).Arithmetic)
      (x : F.slice (A.line a)) (hx : (F.model (A.line a)).AlgebraicPoint x)
      (J : CoeffField) [NumberField J], D.E ≤ J →
      (∀ i, (F.curve (A.line a)).planeModel.F.pos ((F.model (A.line a)).point x) i ∈ J) →
      ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
        (ρ : (F.model (A.line a)).LoopCompletion x →* H), Continuous ρ →
        ∃ K : hG.KernelAt hx ρ, J ≤ K.field ∧
          finrank ℚ K.field ≤ (finrank ℚ J * A.f.natDegree.factorial) * Nat.card ρ.range ^ t := by
  obtain ⟨t,ht⟩ := F.parallel_alphabet A
  refine ⟨t,?_⟩
  intro a hG x hx J hJ hE hm H _ _ _ _ ρ hc
  letI := hJ
  let L := A.line a
  haveI := F.irreducible_slice L
  let G := F.curve L
  let z := G.planeModel.F.pos ((F.model L).point x)
  have ha (i) : a.val i ∈ J := by
    rw [← ((F.range_slice A a z).mp (mem_range_self _)).2]
    exact D.offset_mem hE z hm i
  obtain ⟨T,hT,h₁,h₂,hd⟩ := D.exists_puncture_field a hE ha
  letI := hT
  have hb := D.marked a (hE.trans h₁) (fun i => h₁ (ha i)) x (fun i => h₁ (hm i))
  have hi := hG.constants_of_defined hx h₂ hb
  obtain ⟨S,hS,hs,hn⟩ := ht a ((F.model L).point x)
  obtain ⟨K,hK,hk⟩ := hG.kernel_of_parameters hx T h₂ hi hb hS hs ρ hc
  refine ⟨K,h₁.trans ?_,hk.trans (Nat.mul_le_mul hd (Nat.pow_le_pow_right (Nat.card_pos) hn))⟩
  rintro _ ⟨b,hb,rfl⟩
  exact ⟨b,hK hb,rfl⟩

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
