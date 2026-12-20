import ZilberPink.YRFlatIdeal
import ZilberPink.DiskGaugePair
import ZilberPink.GaugeLineMoving
import ZilberPink.LieDescentUnique

/-!
# Rigidity of a local filtered Lie comparison

In an actual moving presentation, the Betti matrix of a
horizontal automorphism germ preserves the bracket and the
nearby flags. It is the identity modulo the ideal of
adjoint endomorphisms preserving the flag germ.
-/

namespace ZilberPink.Fuchsian

open Coordinates AffineLine Matrix Filter Set
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}

namespace Realization

variable {A : ℂ → Mat r} (C : Realization V A)

theorem filtration_image_near (x : Space P) :
    (model P).Near x (fun y => ∀ p, (C.C x (coord y)).mulVec '' step V.label (V.H x y) p =
      C.filtration y p) := by
  apply ((C.overlap x).and (V.openPatch x x (V.covers x))).mono
  rintro y ⟨hy,hp⟩ p
  rw [← hy hp,filtration,← V.transition_step (V.covers y) hp p,image_image]
  exact image_congr fun v _ => (mulVec_mulVec ..).symm

theorem flatFlagGerm_of_horizontal {F : ℂ → Mat r} (x : Space P)
    (hf : ∀ᶠ t in 𝓝 (coord x), DiskFlow.Between A A F t)
    (h : ∀ᶠ t in 𝓝 (coord x), ∀ y : Space P, coord y = t → ∀ p,
      MapsTo (F t).mulVec (C.filtration y p) (C.filtration y p)) :
    V.FlatFlagGerm x x (C.bettiEnd F x) := by
  have he := DiskFlow.connected_germ (C.equation_near x) (C.equation_near x) hf
  have hg : ∀ᶠ t in 𝓝 (coord x), (C.C x t).det ≠ 0 ∧
      C.C x t * C.bettiEnd F x = F t * C.C x t := by
    filter_upwards [C.equation_near x,he] with t ht he'
    refine ⟨ht.1,?_⟩
    rw [he',DiskFlow.connect,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht.1),mul_one]
    rfl
  have hn {Q : ℂ → Prop} (hq : ∀ᶠ t in 𝓝 (coord x), Q t) :
      (model P).Near x (fun y => Q (coord y)) := by
    refine ⟨0,by simp,{v | Q (v 1)},?_,fun _ _ ht => by simpa using ht⟩
    rw [chart_zero]
    exact (continuous_apply (1 : Fin 2)).continuousAt.eventually hq
  apply ((hn hg).and ((hn h).and (C.filtration_image_near x))).mono
  rintro y ⟨⟨hd,hm⟩,ht,hs⟩ p v hv
  have hu := ht y rfl p
  rw [← hs p] at hu
  obtain ⟨w,hw,heq⟩ := hu (mem_image_of_mem _ hv)
  rw [mulVec_mulVec,← hm,← mulVec_mulVec] at heq
  have hi := congrArg (C.C x (coord y))⁻¹.mulVec heq
  simp only [mulVec_mulVec,← mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec,one_mul] at hi
  rwa [← hi]

end Realization

namespace FilteredLine

variable {z : Space P} {D : V.MonodromySplit (smooth P) z} {a : Fin D.s → ℤ} {A : Data D.s}

theorem Presents.germ_betti (h : Presents D a A) {M : Mat D.s} (hM : Germ a A A (coord z) M) :
    ∃ T : Mat D.s, T.det ≠ 0 ∧ D.E.PreservesBracket T ∧
      D.moving.variation.FlatFlagGerm z z T ∧ (T = 1 → M = 1) := by
  obtain ⟨_,_,C,hf,hb⟩ := h
  obtain ⟨F,G,rfl,hG⟩ := hM
  let L := C.C z (coord z)
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr (C.det z)
  have hg := hG.self_of_nhds.2.2
  refine ⟨C.bettiEnd F z,?_,?_,?_,?_⟩
  · rw [Realization.bettiEnd,det_mul,det_mul]
    exact mul_ne_zero (mul_ne_zero (L.isUnit_nonsing_inv_det hu).ne_zero
      (det_ne_zero_of_right_inverse hg.right)) hu.ne_zero
  · have hk : BracketMap L (D.E.br ℂ) (bracket A (coord z)) := by
      intro u v
      rw [← hb,C.bracket_frame]
    exact ((hk.inv hu.ne_zero).mul hg.forward.2).mul hk
  · refine C.flatFlagGerm_of_horizontal z (hG.mono fun _ ht => ht.1) ?_
    filter_upwards [hG] with t ht y _ p
    rw [hf]
    exact (upper_iff _).mp ht.2.2.forward.1 p
  intro hh
  change L⁻¹ * F (coord z) * L = 1 at hh
  have he := congrArg (fun W => L * W * L⁻¹) hh
  simpa only [mul_assoc,L.mul_nonsing_inv hu,mul_one,one_mul,L.mul_nonsing_inv_cancel_left _ hu] using he

theorem Presents.rigidAt (h : Presents D a A) (hi : D.flatIdeal = ⊥) : RigidAt a A (coord z) := by
  intro M hM
  obtain ⟨T,hd,hb,ht,he⟩ := h.germ_betti hM
  exact he (D.eq_one_of_flatIdeal_bot hi hd hb ht)

theorem Presents.rigidAt_of_simple [LieAlgebra.IsSimple ℂ (D.movingLie ℂ)] (h : Presents D a A)
    (ha : D.moving.variation.data.a (whole (Space P)) ≠ 0) : RigidAt a A (coord z) :=
  h.rigidAt ((LieAlgebra.IsSimple.eq_bot_or_eq_top _).resolve_right (D.flatIdeal_ne_top ha))

end FilteredLine
end
end ZilberPink.Fuchsian
