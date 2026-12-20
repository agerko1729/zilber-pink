import ZilberPink.PermutedSpinRestriction
import ZilberPink.SpinGlobalUnique

/-! Reassembling traceless endomorphisms in a permuted decomposition. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine
variable {r : ℕ} {P : Finset ℂ} {W : Variation (model P) r} {ι : Type} [Fintype ι]
variable {L : Block r} {A B : Mat r}

theorem Block.Traceless.sub (h : L.Traceless A) (k : L.Traceless B) : L.Traceless (A-B) := by
  refine ⟨fun v hv => ?_,by rw [map_sub,trace_sub,h.2,k.2,sub_self]⟩
  rw [sub_mulVec]
  exact L.image.sub_mem (h.1 hv) (k.1 hv)

theorem Block.Traceless.lift (h : L.Traceless A) :
    A * L.proj.sectionMap = L.proj.sectionMap * L.proj.l A := by
  apply Matrix.ext_iff_mulVec.mpr
  intro u
  obtain ⟨w,hw⟩ := h.1 (show L.proj.sectionMap.mulVec u ∈ L.image from ⟨u,rfl⟩)
  change L.proj.sectionMap.mulVec w = A.mulVec (L.proj.sectionMap.mulVec u) at hw
  simp only [MTQuotient.l_apply,←mulVec_mulVec,←hw]
  rw [mulVec_mulVec w,L.proj.right_inv,one_mulVec]

namespace Blocks

variable (K : Blocks W ι)

def pack (E : ι → Mat 3) : Mat r := ∑ j, (K.part j).extend (E j)

theorem lift_pack (E : ι → Mat 3) (j : ι) :
    K.pack E * (K.part j).proj.sectionMap = (K.part j).proj.sectionMap * E j := by
  classical
  rw [pack,Matrix.sum_mul,Finset.sum_eq_single j]
  · rw [Block.extend,Matrix.mul_assoc,(K.part j).proj.right_inv,Matrix.mul_one]
  · intro k _ hk
    rw [Block.extend,Matrix.mul_assoc,K.disjoint k j hk,Matrix.mul_zero]
  simp

theorem project_pack (E : ι → Mat 3) (j : ι) : (K.part j).proj.l (K.pack E) = E j := by
  rw [MTQuotient.l_apply,Matrix.mul_assoc,K.lift_pack,← Matrix.mul_assoc,(K.part j).proj.right_inv,Matrix.one_mul]

theorem traceless_pack (E : ι → Mat 3) (j : ι) (h : (E j).trace = 0) : (K.part j).Traceless (K.pack E) := by
  refine ⟨?_,by rw [K.project_pack,h]⟩
  rintro _ ⟨v,rfl⟩
  refine ⟨(E j).mulVec v,?_⟩
  change (K.part j).proj.sectionMap.mulVec ((E j).mulVec v) = (K.pack E).mulVec ((K.part j).proj.sectionMap.mulVec v)
  rw [mulVec_mulVec,mulVec_mulVec,K.lift_pack]

theorem eq_zero (h : ∀ j, (K.part j).Traceless A) (he : ∀ j, ∃ c : ℂ, (K.part j).proj.l A = c • (1:Mat 3)) :
    A = 0 := by
  rw [←mul_one A,←K.total,Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨c,hc⟩ := he j
  have ht := (h j).2
  rw [hc,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at ht
  have hz := (mul_eq_zero.mp ht).resolve_right (by norm_num)
  rw [←Matrix.mul_assoc,(h j).lift,hc,hz,zero_smul,Matrix.mul_zero,Matrix.zero_mul]

end Blocks

theorem neutral_scalar {Q : Square 3 ℚ} {v : ℂ → Vec 3} {D : ℂ → Mat 3} {x : ℂ} (h : Neutral Q v D x) (c : ℂ) :
    Neutral Q v (fun t => D t + c • (1:Mat 3)) x := by
  obtain ⟨U,hU,S,hS,h⟩ := h
  refine ⟨U,hU,S,hS,fun R he hr t ht s hs hm => ?_⟩
  simpa only [deltaAction,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,add_sub_add_right_eq_sub]
    using h R he hr t ht s hs hm

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
