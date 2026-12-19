import ZilberPink.KummerLifts

/-!
# Irreducibility of a composition and the orbit of a fiber

The coefficient field need not be Galois.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

open Separation

variable {E : CoeffField} [NumberField E]

abbrev view (f : Polynomial E) := f.map (algebraMap E ℂ)

theorem aut_root {f : Polynomial E} (hf : Irreducible f) {x y : ℂ}
    (hx : (view f).eval x = 0) (hy : (view f).eval y = 0) :
    ∃ τ : ℂ ≃+* ℂ, (∀ a : E, τ (a:ℂ) = a) ∧ τ x = y := by
  letI : Fact (Irreducible f) := ⟨hf⟩
  letI := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hf.ne_zero)
  letI : NumberField (AdjoinRoot f) := NumberField.of_module_finite E _
  rw [view,eval_map] at hx hy
  obtain ⟨τ,hτ⟩ := aut_embeddings (AdjoinRoot.lift (algebraMap E ℂ) x hx) (AdjoinRoot.lift (algebraMap E ℂ) y hy)
  refine ⟨τ,fun a => ?_,by simpa only [AdjoinRoot.lift_root] using hτ (AdjoinRoot.root f)⟩
  simpa only [AdjoinRoot.lift_of] using hτ (AdjoinRoot.of f a)

variable {f p : Polynomial E} {z : ℂ} (hi : Irreducible (f.comp p)) (hz : (view f).eval z = 0)
include hi hz

theorem cover_fiber {x y : ℂ} (hx : (view p).eval x = z) (hy : (view p).eval y = z) :
    ∃ τ : ℂ ≃+* ℂ, (∀ a : E, τ (a:ℂ) = a) ∧ τ z = z ∧ τ x = y := by
  have he (x : ℂ) (hx : (view p).eval x = z) : (view (f.comp p)).eval x = 0 := by
    rw [view,map_comp,eval_comp,hx]
    exact hz
  obtain ⟨τ,hτ,hxy⟩ := aut_root hi (he x hx) (he y hy)
  refine ⟨τ,hτ,?_,hxy⟩
  let σ := τ.toRingHom
  have hs : (view p).map σ = view p := by
    unfold view
    rw [Polynomial.map_map,show σ.comp (algebraMap E ℂ) = algebraMap E ℂ from RingHom.ext hτ]
  change σ z = z
  conv_lhs => rw [← hx,← eval₂_at_apply,← eval_map,hs,show σ x = y from hxy,hy]

omit [NumberField E] in
theorem separable_lifts : (view p - C z).Separable := by
  have hh : (view (f.comp p)).Separable := hi.separable.map
  apply hh.of_dvd
  obtain ⟨v,hv⟩ := dvd_iff_isRoot.mpr hz
  refine ⟨v.comp (view p),?_⟩
  rw [view,map_comp]
  change (view f).comp (view p) = _
  rw [hv,mul_comp,sub_comp,X_comp,C_comp]

omit [NumberField E] hi hz in
private theorem equation_degree {K : Type} [Field K] (hm : p.Monic) (hd : 0 < p.natDegree)
    (σ : E →+* K) (z : K) :
    (p.map σ-C z).Monic ∧ (p.map σ-C z).natDegree = p.natDegree := by
  have he := natDegree_map_eq_of_injective σ.injective p
  have hi : (C z).natDegree < (p.map σ).natDegree := by rw [he,natDegree_C]; exact hd
  exact ⟨(hm.map _).sub_of_left (degree_lt_degree hi),(natDegree_sub_eq_left_of_natDegree_lt hi).trans he⟩

omit [NumberField E] in
theorem exists_lifts (hm : p.Monic) (hd : 0 < p.natDegree) :
    ∃ S : Finset ℂ, S.card = p.natDegree ∧ ∀ y, y ∈ S ↔ (view p).eval y = z := by
  obtain ⟨hm,hd⟩ := equation_degree hm hd (algebraMap E ℂ) z
  let q := view p - C z
  let S : Finset ℂ := ⟨q.roots,nodup_roots (separable_lifts hi hz)⟩
  refine ⟨S,(IsAlgClosed.splits q).natDegree_eq_card_roots.symm.trans hd,fun y => ?_⟩
  change y ∈ q.roots ↔ _
  rw [mem_roots hm.ne_zero,IsRoot.def,eval_sub,eval_C,sub_eq_zero]

omit [NumberField E] hi hz in
theorem field_of_lift (hm : p.Monic) (hd : 0 < p.natDegree) {K : CoeffField} [NumberField K] (h : E ≤ K)
    (hK : z ∈ K) {y : ℂ} (hy : (view p).eval y = z) :
    ∃ (F : CoeffField) (_ : NumberField F), K ≤ F ∧ y ∈ F ∧ Module.finrank ℚ F ≤ Module.finrank ℚ K * p.natDegree := by
  let t : K := ⟨z,hK⟩
  let σ := (IntermediateField.inclusion h).toRingHom
  let s := p.map σ - C t
  obtain ⟨hm,hd⟩ := equation_degree hm hd σ t
  have he : s.eval₂ (algebraMap K ℂ) y = 0 := by
    unfold s
    rw [eval₂_sub,eval₂_C,← eval_map,Polynomial.map_map]
    exact sub_eq_zero.mpr hy
  obtain ⟨J,hJ,hi,hz,hr⟩ := Energy.Characters.Equation.field_of_root hm he
  exact ⟨J,hJ,hi,hz,hd ▸ hr⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket
