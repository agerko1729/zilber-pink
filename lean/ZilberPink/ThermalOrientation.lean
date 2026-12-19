import ZilberPink.GaloisPacketMass
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open NumberField RiemannCover GaloisPacket

namespace Places
variable {K : Type*} [Field K] (i : K)

def oriented : Set (K →+* ℂ) := {σ | σ i = Complex.I}

private theorem conj_ne {σ ρ : K →+* ℂ} (hs : σ ∈ oriented i) (hr : ρ ∈ oriented i) :
    ComplexEmbedding.conjugate σ ≠ ρ := by
  intro h
  have he := RingHom.congr_fun h i
  rw [ComplexEmbedding.conjugate_coe_eq,show σ i = Complex.I from hs,show ρ i = Complex.I from hr] at he
  have := congrArg Complex.im he
  norm_num at this

theorem injective_on : InjOn InfinitePlace.mk (oriented i) := by
  intro σ hs ρ hr h
  exact (InfinitePlace.mk_eq_iff.mp h).resolve_right (conj_ne i hs hr)

theorem mult_two {σ : K →+* ℂ} (hs : σ ∈ oriented i) :
    (InfinitePlace.mk σ).mult = 2 := by
  rw [InfinitePlace.mult,if_neg]
  intro h
  exact conj_ne i hs hs (ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_mk_iff.mp h))

theorem representatives (hi : i^2 = -1) :
    ∃ f : InfinitePlace K → (K →+* ℂ), (∀ v, InfinitePlace.mk (f v) = v ∧ f v ∈ oriented i) ∧
      ∀ σ ∈ oriented i, f (InfinitePlace.mk σ) = σ := by
  have h (v : InfinitePlace K) : ∃ σ, InfinitePlace.mk σ = v ∧ σ ∈ oriented i := by
    have he : v.embedding i * v.embedding i = Complex.I*Complex.I := by
      rw [← map_mul,← pow_two,hi,map_neg,map_one,Complex.I_mul_I]
    rcases mul_self_eq_mul_self_iff.mp he with h | h
    · exact ⟨v.embedding,v.mk_embedding,h⟩
    refine ⟨ComplexEmbedding.conjugate v.embedding,(InfinitePlace.mk_conjugate_eq _).trans v.mk_embedding,?_⟩
    change ComplexEmbedding.conjugate v.embedding i = Complex.I
    rw [ComplexEmbedding.conjugate_coe_eq,h]
    simp
  choose f hf using h
  exact ⟨f,hf,fun σ hσ => injective_on i (hf _).2 hσ (hf _).1⟩

end Places

namespace Places
variable {K L : SubfieldQ} {h : K ≤ L} {g : GalQ}

theorem packet_oriented {i : K} (hi : embedding K g i = Complex.I) :
    packet h g ⊆ oriented (IntermediateField.inclusion h i) := by
  intro σ hσ
  exact (RingHom.congr_fun hσ i).trans hi

end Places
end
end ZilberPink.Thermal
