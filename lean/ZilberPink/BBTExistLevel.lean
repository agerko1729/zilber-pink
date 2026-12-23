import ZilberPink.BBTExistOrientation
import ZilberPink.BBTExistChange
import ZilberPink.BBTLegendreDomain
import ZilberPink.ConjugateGroup
import ZilberPink.BBTLegendreLevel

/-!
# The full modular level under a change of orientation
-/

/-!
## The full flag domain in an arbitrary elliptic marking

The open mapping argument of `UpperCharts.domain_eq_univ` applies
in a translated, reordered and reoriented basis.
-/

namespace ZilberPink.Coordinates

open Function Filter Set DomainQuotient UpperCharts
open scoped Topology UpperHalfPlane Matrix.Norms.Elementwise
noncomputable section

namespace ShiftedChange
variable {w : ℤ} {a : Fin 2 → ℤ} {Q : Matrix (Fin 2) (Fin 2) ℚ}
    (S : ShiftedChange w a Q 1 UpperCharts.label UpperCharts.form)

include S in
theorem domain_eq_univ {D : Set (polarizedFrames w a Q)} (hc : IsClosed D) (hn : D.Nonempty)
    (hf : FlagInvariant D) (hp : ∀ C : D, Nonempty (Parameter C 1)) : D = univ := by
  have hs (A B : polarizedFrames w a Q) (ha : A ∈ D)
      (he : slope (S.move A.val) = slope (S.move B.val)) : B ∈ D := by
    obtain ⟨B',hb,hh⟩ := hf _ ⟨A,ha,rfl⟩ _ B.property.1
      (S.steps_iff.mp ((steps_iff_slope (S.maps B.property) (S.maps A.property)).mpr he.symm))
    exact (Subtype.ext hh : B' = B) ▸ hb
  let lFlag := S.frames.symm ∘ upperFlag
  have heL (v : ℍ) : slope (S.move (lFlag v).val) = (v : ℂ) := by
    change slope (S.move (S.reverse.move _)) = _
    rw [S.move_reverse]
    exact slope_frame _ _
  let W := lFlag ⁻¹' D
  have hw : W.Nonempty := by
    obtain ⟨C,hC⟩ := hn
    let v : ℍ := ⟨_,(upper_column (S.maps C.property)).2⟩
    exact ⟨v,hs C _ hC (heL v).symm⟩
  have ho : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    let C : D := ⟨lFlag v,hv⟩
    obtain ⟨P⟩ := hp C
    let l := fun t : ℂ => (fun _ : Fin 1 => t)
    let g := fun t : ℂ => slope (S.move (P.lift (l t)).val.val)
    have h₀ : g 0 = (v : ℂ) := by
      change slope (S.move (P.lift 0).val.val) = _
      rw [P.center]
      exact heL v
    have hl : AnalyticAt ℂ l 0 := AnalyticAt.pi fun _ => analyticAt_id
    have ha : AnalyticAt ℂ g 0 :=
      ((analytic_slope (S.maps (P.lift 0).val.property)).comp_of_eq
        ((S.move.analyticAt _).comp_of_eq P.analytic rfl) rfl).comp_of_eq hl rfl
    rcases ha.eventually_constant_or_nhds_le_map_nhds with he | he
    · obtain ⟨U,hU,hu⟩ := P.unique
      have ht : ∀ᶠ t in 𝓝 (0 : ℂ), l t ∈ U := hl.continuousAt.eventually hU
      obtain ⟨t,ht',ht,hg⟩ := (eventually_mem_nhdsWithin.and ((ht.and he).filter_mono
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 0))).exists
      have heq := hu (l t) ht 0 (mem_of_mem_nhds hU)
        (S.steps_iff.mp ((steps_iff_slope (S.maps (P.lift (l t)).val.property)
          (S.maps (P.lift 0).val.property)).mpr hg))
      exact (ht' (congrFun heq 0)).elim
    rw [h₀] at he
    have h : range g ∈ 𝓝 (v : ℂ) := he range_mem_map
    filter_upwards [(UpperHalfPlane.continuous_coe.tendsto v).eventually h] with w hw
    obtain ⟨t,ht⟩ := hw
    exact hs _ _ (P.lift (l t)).property (ht.trans (heL w).symm)
  have hw' : W = univ := IsClopen.eq_univ ⟨hc.preimage (S.frames.symm.continuous.comp continuous_upperFlag),ho⟩ hw
  apply eq_univ_of_forall
  intro C
  let v : ℍ := ⟨_,(upper_column (S.maps C.property)).2⟩
  have hv : v ∈ W := hw' ▸ mem_univ _
  exact hs (lFlag v) C hv (heL v)

end ShiftedChange

namespace Variation
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (V : Variation M 2)

theorem hodgeDomain_eq_univ_of_elliptic (hs : M.Smooth) (ha : V.data.a (whole X) = 1) (z : X)
    (S : ShiftedChange V.weight V.label (V.Q z) 1 UpperCharts.label UpperCharts.form) :
    V.hodgeDomain z = univ := by
  apply S.domain_eq_univ
  · exact (V.rational_genericGroup hs z).isClosed_genericDomain
      (V.polarized z z (V.covers z)) (V.torus_subset_genericGroup z)
  · exact ⟨_,V.transportedFrame_mem_hodgeDomain hs (.refl (M.point z))⟩
  · exact V.hodgeDomain_flagInvariant z
  intro C
  have h := V.exists_hodgeParameter hs C
  rw [ha] at h
  exact h

end Variation
end
end ZilberPink.Coordinates

/-!
## The induced holomorphic isomorphism of full flag quotients
-/

namespace ZilberPink.Coordinates.ShiftedChange
open Set Filter DomainQuotient
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w w' : ℤ} {a a' : Fin r → ℤ} {Q Q' : Matrix (Fin r) (Fin r) ℚ}
    (S : ShiftedChange w a Q w' a' Q')
    {D : Set (polarizedFrames w a Q)} {D' : Set (polarizedFrames w' a' Q')}
    {Γ Γ' : Subgroup (RationalChange r)}

theorem move_mul (f : RationalChange r) (B : Mat r) :
    S.move (f.l * B) = (S.e * f * S.e⁻¹).l * S.move B := by
  rw [S.move_apply,S.move_apply,RationalChange.mul_l,RationalChange.mul_l,RationalChange.inv_l]
  change _ = ColumnOrder.reorder S.σ ((S.e.l * f.l * S.e.v) * (S.e.l * B))
  rw [mul_assoc,← mul_assoc S.e.v,S.e.vl,one_mul,mul_assoc]

theorem preserves (hΓ : ∀ f ∈ Γ, S.e * f * S.e⁻¹ ∈ Γ')
    {B C : polarizedFrames w a Q} (h : PolarizedQuotient.mk Γ B = PolarizedQuotient.mk Γ C) :
    PolarizedQuotient.mk Γ' (S.frames B) = PolarizedQuotient.mk Γ' (S.frames C) := by
  obtain ⟨f,hf,he⟩ := (PolarizedQuotient.mk_eq_iff Γ _ _).mp h
  have hh (p : ℤ) : step a C.val p = step a (f.l * B.val) p :=
    (he p).trans (columnSpace_mul ..).symm
  refine (PolarizedQuotient.mk_eq_iff Γ' _ _).mpr ⟨_,hΓ f hf,fun p => ?_⟩
  change step a' (S.move C.val) p = _ '' step a' (S.move B.val) p
  rw [S.steps_eq hh p,S.move_mul]
  exact columnSpace_mul ..

def identification (hD : D = univ) (hD' : D' = univ) (he : S.e.conjugateGroup Γ = Γ') :
    Identification Γ D Γ' D' where
  frame :=
    { toFun := fun B => ⟨S.frames B.val,hD'.symm ▸ mem_univ _⟩
      invFun := fun C => ⟨S.frames.symm C.val,hD.symm ▸ mem_univ _⟩
      left_inv := fun B => Subtype.ext (S.frames.symm_apply_apply B.val)
      right_inv := fun C => Subtype.ext (S.frames.apply_symm_apply C.val)
      continuous_toFun := (S.frames.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (S.frames.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  eq_class := by
    intro B C
    constructor
    · intro h
      have hm (f) (hf : f ∈ Γ') : S.reverse.e * f * S.reverse.e⁻¹ ∈ Γ := by
        rw [← he] at hf
        exact (S.e.mem_conjugateGroup Γ f).mp hf
      have hh := S.reverse.preserves hm (congrArg Subtype.val h)
      change PolarizedQuotient.mk Γ (S.frames.symm (S.frames B.val)) =
        PolarizedQuotient.mk Γ (S.frames.symm (S.frames C.val)) at hh
      rw [S.frames.symm_apply_apply,S.frames.symm_apply_apply] at hh
      exact Subtype.ext hh
    intro h
    have hm (f) (hf : f ∈ Γ) : S.e * f * S.e⁻¹ ∈ Γ' := by rw [← he]; simpa
    exact Subtype.ext (S.preserves hm (congrArg Subtype.val h))
  left := isQuotientMap_of_closed (by rw [hD]; exact isClosed_univ) (by rw [hD]; exact subset_univ _)
  right := isQuotientMap_of_closed (by rw [hD']; exact isClosed_univ) (by rw [hD']; exact subset_univ _)

theorem pullback {E : Identification Γ D Γ' D'}
    (he : ∀ B, (E.frame B).val.val = S.move B.val.val) {x : DomainQuotient Γ D}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {v : DomainQuotient Γ' D' → F}
    (hv : Holomorphic univ (E.homeo x) v) : Holomorphic univ x (v ∘ E.homeo) := by
  obtain ⟨C,hc,g,hg,h⟩ := hv
  obtain ⟨B,rfl⟩ := E.frame.surjective C
  refine ⟨B,E.homeo.injective ((E.homeo_project B).trans hc),g ∘ S.move,
    hg.comp_of_eq (S.move.analyticAt _) (he B).symm,?_⟩
  filter_upwards [(E.frame.continuous.tendsto B).eventually h] with T ht _
  change g (S.move T.val.val) = v (E.homeo (project T))
  rw [← he T,E.homeo_project]
  exact ht (mem_univ _)

end
end ZilberPink.Coordinates.ShiftedChange

/-! ## Change of orientation -/

namespace ZilberPink.Coordinates
open UpperCharts Legendre.Modular Set
noncomputable section

private theorem form_det (T : Mat 2) (v u : Vec 2) :
    pairing form (T.mulVec v) (T.mulVec u) = T.det * pairing form v u := by
  simp only [alternating,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.det_fin_two]
  ring

private theorem conj_mem_level {e f : RationalChange 2} (he : e.integral) (hf : f ∈ level) :
    e * f * e⁻¹ ∈ level := by
  refine ⟨RationalChange.integral_comp (RationalChange.integral_comp he hf.1) ⟨he.2,he.1⟩,?_⟩
  intro v u
  rw [RationalChange.mul_l,RationalChange.mul_l,RationalChange.inv_l,mul_assoc,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    form_det,hf.2,← form_det]
  simp only [Matrix.mulVec_mulVec,e.lv,Matrix.one_mulVec]

theorem conjugate_modular_level {e : RationalChange 2} (he : e.integral) : e.conjugateGroup level = level := by
  ext f
  rw [RationalChange.mem_conjugateGroup]
  constructor
  · intro h
    simpa [mul_assoc] using conj_mem_level he h
  intro h
  simpa using conj_mem_level (e := e⁻¹) ⟨he.2,he.1⟩ h

namespace ShiftedChange
variable {w : ℤ} {a : Fin 2 → ℤ} {Q : Matrix (Fin 2) (Fin 2) ℚ}
    (S : ShiftedChange w a Q 1 UpperCharts.label UpperCharts.form)

include S in
theorem mem_modular_iff (f : RationalChange 2) :
    f ∈ level ↔ f.integral ∧ ∀ v u, pairing Q (f.l.mulVec v) (f.l.mulVec u) = pairing Q v u := by
  have h (u v : Vec 2) : pairing Q u v = ((S.c : ℂ) * S.e.l.det) * pairing UpperCharts.form u v := by
    rw [S.form,form_det,mul_assoc]
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr S.pos.ne') S.e.det_left_ne_zero
  constructor
  · exact fun hf => ⟨hf.1,fun v u => by rw [h,h,hf.2]⟩
  rintro ⟨hf,he⟩
  exact ⟨hf,fun v u => mul_left_cancel₀ hn (by rw [← h,← h,he])⟩

end ShiftedChange

namespace Variation
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (V : Variation M 2) (hs : M.Smooth)
    (hp : 0 < V.data.p (whole X)) (z : X)

include hp in
theorem monodromy_le_modular_level : V.monodromyGroup z ≤ level := by
  obtain ⟨S,_⟩ := V.exists_elliptic_change hp z
  rintro e ⟨γ,rfl⟩
  exact (S.mem_modular_iff _).mpr ⟨V.transportChange_integral γ,V.transportChange_isometry γ⟩

include hp hs in
theorem hodgeDomain_eq_univ_of_rank_two : V.hodgeDomain z = univ := by
  obtain ⟨S,_⟩ := V.exists_elliptic_change hp z
  have hd := V.domain_le_one_low_rank (by decide) (whole X)
  have hh := V.period_le_domain (whole X)
  exact V.hodgeDomain_eq_univ_of_elliptic hs (by omega) z S

include hp in
theorem arithmetic_modular_level : V.ArithmeticLevel hs z level := by
  obtain ⟨S,_⟩ := V.exists_elliptic_change hp z
  have hh := V.hodgeDomain_eq_univ_of_rank_two hs hp z
  have hd : V.PreservesDomain z level := by
    rintro e he _ ⟨B,hb,rfl⟩
    refine ⟨e.moveFrame ((S.mem_modular_iff e).mp he).2 B,?_,rfl⟩
    rw [hh]
    exact mem_univ _
  have hl : V.integralDomainGroup hs z ≤ level := fun e he =>
    (S.mem_modular_iff _).mpr ⟨he.1.1,V.integralDomainGroup_isometry hs z e he⟩
  refine ⟨hd,V.integralDomainGroup_relIndex hs z hd (fun _ h => h.1)
    (fun _ h => ((S.mem_modular_iff _).mp h).2),?_⟩
  rw [Subgroup.relIndex_eq_one.mpr hl]
  exact one_ne_zero

end Variation
end
end ZilberPink.Coordinates
