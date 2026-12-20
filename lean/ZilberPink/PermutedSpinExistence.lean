import ZilberPink.PermutedSpinUnique
import ZilberPink.PermutedDerivBlock
import ZilberPink.PermutedIdealLive
import ZilberPink.PermutedBlocksProject

/-!
# Existence of corrections from ternary moving ideals

The bracket in the adapted realization controls all off-block
directions at once, even if monodromy permutes the ideals.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation Infinitesimal DiskFlow
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {z : Space P} {ι : Type} [Fintype ι]
variable (D : V.MonodromySplit (smooth P) z) (K : Blocks D.moving.variation ι)
    (hK : ∀ j, ∃ J, IsAtom J ∧ Supported D J (K.part j))
variable {A : ℂ → Mat D.s} (C : Realization D.moving.variation A) (hA : Regular P A)
    {b : Fin D.s → ℂ → Mat D.s} (hb : ∀ j, Regular P (b j))
    (he : ∀ x u v, C.bracket (D.E.br ℂ) x u v = ∑ j, u j • ((b j (coord x)).mulVec v))

include hK hA hb he in
theorem exists_canonical {i : Space P} {x : ℂ}
    (h : ∀ᶠ t in 𝓝 x, AtSite D.moving.variation i (C.C i) t ∧ Agrees C i t ∧ Fundamental A (C.C i) t)
    (hl : ∀ j, ∃ v, (K.part j).Live D.moving.variation i v x) (δ : ArithmeticDerivation) :
    ∃ B, K.Canonical C δ B x ∧ ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B t := by
  have hx := h.self_of_nhds.1.1
  have ha : Motion δ 0 x A (arithVel δ A) := Drift.regular hA hx
  obtain ⟨_,B,_,_,hB⟩ := exists_normalized ha.left ha.right
  have hs := hB.mono fun _ ht => ht.2
  have hf := h.mono fun _ ht => ht.2.2.2
  have ht : ∀ᶠ t in 𝓝 x, AtSite D.moving.variation i (C.C i) t ∧ Sample δ (C.C i) B t := by
    filter_upwards [h,hs.eventually_nhds,hf.eventually_nhds] with t ht hb hu
    exact ⟨ht.1,Sample.of_system hA ht.1.1 hb hu ht.2.2.1⟩
  have hd (j) : ∀ᶠ t in 𝓝 x, (K.part j).Traceless (discrepancy δ (C.C i) B t - discrepancy δ (C.C i) B x) := by
    obtain ⟨J,_,hJ⟩ := hK j
    exact Block.traceless_discrepancy D (K.part j) hJ.image hb he hx
      (h.mono fun _ ht => ht.2.1) (ht.mono fun _ hu => hu.2)
  obtain ⟨E,hE⟩ := K.exists_pinned D.moving.weighted.weight hl ht hd
  obtain ⟨G,hg,hG⟩ := shift_solution E h.self_of_nhds.2.2.1 hf hs
  exact ⟨G,⟨i,h.mono fun _ ht => ht.2,hE.congr hg.symm⟩,hG⟩

include hK hA hb he in
theorem localCorrections (hs : FlatForm.Adapted C (fun _ => 1)) (δ : ArithmeticDerivation) :
    LocalCorrections P A (arithVel δ A) := by
  refine ⟨K.Canonical C δ,fun _ _ _ h => h.near,?_,fun t ht F G h k hf hg => ?_⟩
  · intro x hx
    let i := AffineLine.of x hx
    have hv : ∀ᶠ t in 𝓝[≠] x, ∀ j, ∃ v, (K.part j).Live D.moving.variation i v t := by
      refine eventually_all.mpr fun j => ?_
      obtain ⟨J,hJ,hL⟩ := hK j
      exact live_near D J (K.part j) hJ hL.image hL.kills i (hL.form i)
    have hu : ∀ᶠ t in 𝓝 (coord i), AtSite D.moving.variation i (C.C i) t ∧ Agrees C i t ∧ Fundamental A (C.C i) t := by
      filter_upwards [(PathCover.isOpen_punctured P).eventually_mem (coord_notMem i),hs.flat_steps i,
        agrees_near C i,C.equation_near i] with t ht hm hg hd
      exact ⟨⟨ht,hm.1,by simpa only [FlatForm.flat,mul_one] using hm.2⟩,hg,hd⟩
    filter_upwards [hv,hu.eventually_nhds.filter_mono nhdsWithin_le_nhds] with t ht hf
    exact exists_canonical D K hK C hA hb he hf ht δ
  exact ⟨0,by rw [h.unique k ht hf hg,sub_self,zero_smul]⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
