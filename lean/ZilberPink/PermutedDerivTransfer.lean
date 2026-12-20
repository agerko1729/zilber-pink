import ZilberPink.PermutedSpinLive
import ZilberPink.SpinInnerNeutral

/-!
# Changing markings of a moving ternary block

Conjugation commutes with restriction in corresponding
blocks. Local rational symmetries only depend on the
highest line and survive a change of its generator.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

theorem Neutral.of_proportional {Q : Square 3 ℚ} {v u : ℂ → Vec 3} {D : ℂ → Mat 3} {x : ℂ}
    (h : Neutral Q v D x) (he : ∀ᶠ t in 𝓝 x, ∃ c : ℂ, c ≠ 0 ∧ v t = c • u t) : Neutral Q u D x := by
  obtain ⟨U,hU,L,hL,hh⟩ := h
  refine ⟨U ∩ {t | ∃ c : ℂ, c ≠ 0 ∧ v t = c • u t},inter_mem hU he,L,hL,?_⟩
  rintro R hR hl t ⟨ht,a,_,ha⟩ s ⟨hs,b,hb,hb'⟩ ⟨c,hc⟩
  refine hh R hR hl t ht s hs ⟨a * c / b,?_⟩
  rw [ha,hb',mulVec_smul,hc,smul_smul,smul_smul,div_mul_cancel₀ _ hb]

namespace Permuted.Block.Identifies

open AffineLine PlaneVariation
variable {r : ℕ} {L T : Block r} {R : RationalChange r} {e : RationalChange 3}
    (h : L.Identifies T R e)
include h

theorem reverse_section : R.v * T.proj.sectionMap = L.proj.sectionMap * e.v := by
  rw [← Matrix.mul_one T.proj.sectionMap,← e.lv,← Matrix.mul_assoc T.proj.sectionMap,← h.1]
  simp only [← Matrix.mul_assoc,R.vl,Matrix.one_mul]

theorem project_act (A : Mat r) : T.proj.l (R.act A) = e.act (L.proj.l A) := by
  simp only [RationalChange.act,MTQuotient.l_apply,Matrix.mul_assoc,h.reverse_section]
  rw [← Matrix.mul_assoc T.proj.q,h.2.1,Matrix.mul_assoc]

theorem traceless {D : Mat r} (hd : L.Traceless D) : T.Traceless (R.act D) := by
  constructor
  · rintro _ ⟨u,rfl⟩
    obtain ⟨v,hv⟩ := hd.1 (show L.proj.sectionMap.mulVec (e.v.mulVec u) ∈ L.image from ⟨_,rfl⟩)
    change L.proj.sectionMap.mulVec v = D.mulVec (L.proj.sectionMap.mulVec (e.v.mulVec u)) at hv
    refine ⟨e.l.mulVec v,?_⟩
    change T.proj.sectionMap.mulVec (e.l.mulVec v) = (R.l * D * R.v).mulVec (T.proj.sectionMap.mulVec u)
    rw [mulVec_mulVec,← h.1,← mulVec_mulVec,hv]
    simp only [mulVec_mulVec,Matrix.mul_assoc,h.reverse_section]
  rw [h.project_act,RationalChange.act,trace_mul_comm,← mul_assoc,e.vl,one_mul,hd.2]

variable {P : Finset ℂ} {W : Variation (model P) r} {i j : Space P} {u v : ℂ → Vec 3} {x : ℂ}

theorem proportional (hv : L.Live W i v x) (hu : T.Live W j u x)
    (hx : ∀ᶠ t in 𝓝 x, ∃ hi : line P t ∈ W.patch i, ∃ hj : line P t ∈ W.patch j, W.transition hj hi = R) :
    ∀ᶠ t in 𝓝 x, ∃ c : ℂ, c ≠ 0 ∧ e.l.mulVec (v t) = c • u t := by
  obtain ⟨a,A,_,hA⟩ := hv
  obtain ⟨b,B,hm,hB⟩ := hu
  filter_upwards [hA,hB,hx] with t ht hs hp
  obtain ⟨hi,hj,hr⟩ := hp
  have hi' := ht.1.2.2.maps_step ht.1.1.basis (W.polarized _ _ hi).basis 1 (piece_le_step le_rfl ht.2.2)
  have hj' := (W.transition_step hj hi 1).subset ⟨_,hi',rfl⟩
  have hk := hs.1.2.1.maps_step (W.polarized _ _ hj).basis hs.1.1.basis 1 hj'
  rw [hr,mulVec_mulVec,h.2.1,mulVec_mulVec,Matrix.mul_assoc,L.proj.right_inv,mul_one] at hk
  obtain ⟨c,hc⟩ := highest_multiple hs.1.1 hm.shape hs.2.1 hs.2.2 hk
  refine ⟨c,fun he => ht.2.1 ?_,hc⟩
  rw [he,zero_smul] at hc
  rw [← one_mulVec (v t),← e.vl,← mulVec_mulVec,hc,mulVec_zero]

theorem neutral (hv : L.Live W i v x) (hu : T.Live W j u x)
    (hx : ∀ᶠ t in 𝓝 x, ∃ hi : line P t ∈ W.patch i, ∃ hj : line P t ∈ W.patch j, W.transition hj hi = R)
    {D : ℂ → Mat r} (hd : Neutral L.Q v (fun t => L.proj.l (D t)) x) :
    Neutral T.Q u (fun t => T.proj.l (R.act (D t))) x := by
  apply Neutral.of_proportional _ (h.proportional hv hu hx)
  exact hd.isometry e h.2.2 .rfl (.of_forall fun t => h.project_act (D t))

end Permuted.Block.Identifies
end
end ZilberPink.Fuchsian.SpinSquare
