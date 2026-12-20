import ZilberPink.GaugeRigidity
import ZilberPink.AANLoopChange
import ZilberPink.GOOpenPaths

/-!
# Realizing Betti comparison germs in an adapted frame
-/

namespace ZilberPink.Fuchsian

open Set Filter Coordinates AffineLine Matrix DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    {D : V.MonodromySplit (smooth P) z}

private theorem near_coord {Q : ℂ → Prop} (h : (model P).Near z (fun y => Q (coord y))) :
    ∀ᶠ t in 𝓝 (coord z), Q t := by
  obtain ⟨U,hU,hh⟩ := h.in_chart (j := 0) (by simp)
  rw [chart_zero] at hU
  have hc : Continuous (fun t : ℂ => ![(1:ℂ),t]) := continuous_pi (by intro i; fin_cases i <;> fun_prop)
  filter_upwards [hc.continuousAt.eventually hU,P.finite_toSet.isClosed.isOpen_compl.mem_nhds (coord_notMem z)] with t ht hn
  exact hh (of t hn) (by simp) (by simpa using ht)

theorem Realization.bracketMap_near {A : ℂ → Mat D.s} (C : Realization D.moving.variation A) :
    (model P).Near z (fun y => BracketMap (C.C z (coord y)) (D.E.br ℂ) (C.bracket (D.E.br ℂ) y)) := by
  let W := D.moving.variation
  obtain ⟨U,hU,hp,hpath⟩ := (model P).exists_local_paths_in_open (smooth P) isOpen_univ univ_nonempty
    (W.openPatch z z (W.covers z))
  apply (hU.and (C.overlap z)).mono
  rintro y ⟨hy,he⟩
  obtain ⟨γ,hγ⟩ := hpath z ⟨hU.self,mem_univ _⟩ y ⟨hy,mem_univ _⟩
  have ht : W.transportChange γ = W.transition (W.covers y) (hp hy) * W.transition (W.covers z) (W.covers z) :=
    W.transportChange_in γ (fun t => (hγ t).1) (W.covers z) (hp hy)
  rw [W.transition_self,mul_one] at ht
  rw [← he (hp hy),← ht]
  exact (show BracketMap (C.C y (coord y)) (D.E.br ℂ) _ from fun u v => (C.bracket_frame _ y u v).symm).mul
    (D.transport_preserves_bracket γ)

namespace FilteredLine

variable {a : Fin D.s → ℤ} {A : Data D.s}

theorem respects_connect (C : Realization D.moving.variation (A none))
    (hf : ∀ x p, C.filtration x p = step a 1 p)
    (hb : ∀ x u v, C.bracket (D.E.br ℂ) x u v = bracket A (coord x) u v)
    {T : Mat D.s} (hT : D.E.PreservesBracket T) (hs : D.moving.variation.FlatFlagGerm z z T) :
    ∀ᶠ t in 𝓝 (coord z), Respects a A A t (connect (C.C z) (C.C z) T t) := by
  have hm := (C.filtration_image_near z).and (C.bracketMap_near.and hs)
  have hr : (model P).Near z (fun y => (C.C z (coord y)).det ≠ 0 →
      Respects a A A (coord y) (connect (C.C z) (C.C z) T (coord y))) := by
    refine hm.mono ?_
    rintro y ⟨he,hbr,hp⟩ hd
    let L := C.C z (coord y)
    have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hd
    change Respects a A A (coord y) (L*T*L⁻¹)
    refine ⟨(upper_iff _).mpr ?_,?_⟩
    · intro p
      rw [← hf y,← he p]
      rintro _ ⟨v,hv,rfl⟩
      refine ⟨T.mulVec v,hp p _ hv,?_⟩
      change L.mulVec _ = (L*T*L⁻¹).mulVec (L.mulVec _)
      simp only [mulVec_mulVec,mul_assoc,L.nonsing_inv_mul hu,mul_one]
    have ha : BracketMap L (D.E.br ℂ) (bracket A (coord y)) := fun u v => (hbr u v).trans (hb y _ _)
    exact (ha.mul hT).mul (ha.inv hd)
  have he : ∀ᶠ t in 𝓝 (coord z), (C.C z t).det ≠ 0 → Respects a A A t (connect (C.C z) (C.C z) T t) :=
    near_coord hr
  exact (he.and (C.equation_near z)).mono fun _ ht => ht.1 ht.2.1

theorem Presents.betti_eq_one (h : Presents D a A) (hr : RigidAt a A (coord z))
    {T : Mat D.s} (hd : T.det ≠ 0) (hb : D.E.PreservesBracket T) (hs : D.moving.variation.FlatFlagGerm z z T) :
    T = 1 := by
  obtain ⟨_,_,C,hf,hk⟩ := h
  let L := C.C z
  let F := connect L L
  have hu := isUnit_iff_ne_zero.mpr hd
  have hi : D.E.PreservesBracket T⁻¹ := BracketMap.inv hb hd
  have ht : D.moving.variation.FlatFlagGerm z z T⁻¹ := by
    apply D.moving.variation.flatFlagSpace_cancel_right z hd hs
    rw [T.nonsing_inv_mul hu]
    refine hs.mono fun _ _ p v hv => ?_
    rwa [one_mulVec]
  have he : ∀ᶠ t in 𝓝 (coord z), Along a A A (F T) (F T⁻¹) t := by
    filter_upwards [C.equation_near z,respects_connect C hf hk hb hs,respects_connect C hf hk hi ht]
      with t hc h₁ h₂
    have hl : Fundamental (A none) L t := hc
    have hv := isUnit_iff_ne_zero.mpr hl.1
    refine ⟨hl.connects hl _,hl.connects hl _,?_,?_,h₁,h₂⟩ <;>
      simp only [F,connect,mul_assoc,(L t).nonsing_inv_mul_cancel_left _ hv,
        T.nonsing_inv_mul_cancel_left _ hu,T.mul_nonsing_inv_cancel_left _ hu,(L t).mul_nonsing_inv hv]
  have hm : F T (coord z) = 1 := hr _ ⟨_,_,rfl,he⟩
  have hv : IsUnit (L (coord z)).det := isUnit_iff_ne_zero.mpr (C.det z)
  have h' := congrArg (fun R => (L (coord z))⁻¹ * R * L (coord z)) hm
  simpa only [F,connect,mul_assoc,(L (coord z)).nonsing_inv_mul_cancel_left _ hv,
    (L (coord z)).nonsing_inv_mul hv,mul_one,one_mul] using h'

end FilteredLine
end
end ZilberPink.Fuchsian
