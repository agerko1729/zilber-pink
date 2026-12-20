import ZilberPink.BBTExistOrientation
import ZilberPink.BBTExistDomain
import ZilberPink.BBTExistIdentification
import ZilberPink.BBTLegendreLevel

/-!
# The full modular level under a change of orientation
-/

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
