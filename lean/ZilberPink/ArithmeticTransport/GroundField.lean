import ZilberPink.AALNumberField
import ZilberPink.AdherenceGeneric
import ZilberPink.ArithmeticTransport.Compactness
import ZilberPink.ArithmeticTransport.Conjugation
import ZilberPink.FrameConjugateModel
import ZilberPink.GaugeFamilyDensity
import ZilberPink.TupleOrbits

/-!
# Choosing a number field for the marked family

A field automorphism may have different complex lifts fixing the two
parameters. Agreement on algebraic numbers suffices to transport labels.
-/

/-!
## Algebraic parameters for a finite tuple of complex constants

It suffices to fix the coefficients of generators of the tuple's
relation ideal over the algebraic numbers. Applying the same test
to the inverse automorphism gives equality of the relation ideals
-/

namespace ZilberPink.Specialization
open Set Function FrameConjugate
noncomputable section
variable {n : ℕ}
local notation "K" => algebraicClosure ℚ ℂ

private theorem on_relations (σ : ℂ ≃+* ℂ) (x : Fin n → ℂ) (p : MvPolynomial (Fin n) K) :
    value (σ ∘ x) (p.map (onConstants σ)) = σ (value x p) := by
  have h : (value (σ ∘ x)).comp (MvPolynomial.map (onConstants σ)) = σ.toRingHom.comp (value x) := by
    ext <;> simp [value, onConstants]
  exact DFunLike.congr_fun h p

theorem algebraic_tuple (x : Fin n → ℂ) :
    ∃ S : Finset ℂ, (∀ c ∈ S, IsAlgebraic ℚ c) ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) → ∃ τ : ArithmeticAut, τ ∘ x = σ ∘ x := by
  classical
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian (RingHom.ker (value x))
  let S := (F.biUnion fun p => p.coeffs).image (algebraMap K ℂ)
  have h (σ : ℂ ≃+* ℂ) (hs : ∀ c ∈ S, σ c = c) : Specializes x (σ ∘ x) := by
    change RingHom.ker (value x) ≤ RingHom.ker (value (σ ∘ x))
    rw [←hF, Submodule.span_le]
    intro p hp
    have he : p.map (onConstants σ) = p := by
      ext1 i
      rw [MvPolynomial.coeff_map]
      by_cases hi : p.coeff i = 0
      · rw [hi, map_zero]
      exact Subtype.ext (hs _ (Finset.mem_image_of_mem _
        (Finset.mem_biUnion.mpr ⟨p, hp, MvPolynomial.coeff_mem_coeffs i hi⟩)))
    have hx : p ∈ RingHom.ker (value x) := hF ▸ Submodule.subset_span hp
    change value x p = 0 at hx
    change value (σ ∘ x) p = 0
    rw [←he, on_relations, hx, map_zero]
  refine ⟨S, ?_, fun σ hs => exists_arithmeticAut (h σ hs) ?_⟩
  · intro c hc
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
    exact mem_algebraicClosure_iff.mp u.property
  have ht := h σ.symm (fun c hc => σ.symm_apply_eq.mpr (hs c hc).symm)
  intro p hp
  change value (σ ∘ x) p = 0 at hp
  have hu := on_relations σ.symm (σ ∘ x) p
  rw [show σ.symm ∘ (σ ∘ x) = x from funext fun _ => σ.symm_apply_apply _, hp, map_zero] at hu
  have he : value (σ.symm ∘ x) (p.map (onConstants σ.symm)) = 0 := ht _ hu
  rw [on_relations, map_eq_zero] at he
  exact he

theorem algebraic_parameters (E : Finset ℂ) :
    ∃ S : Finset ℂ, (∀ c ∈ S, IsAlgebraic ℚ c) ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) → ∃ τ : ArithmeticAut, ∀ c ∈ E, τ c = σ c := by
  let e := Fintype.equivFin E
  obtain ⟨S, hS, h⟩ := algebraic_tuple (fun i => (e.symm i).val)
  refine ⟨S, hS, fun σ hs => ?_⟩
  obtain ⟨τ, ht⟩ := h σ hs
  exact ⟨τ, fun c hc => by simpa using congrFun ht (e ⟨c, hc⟩)⟩

end
end ZilberPink.Specialization

/-!
## Adjust the complex lift of an arithmetic automorphism at a generic tuple
-/

namespace ZilberPink.Energy.Characters.Family
open Coordinates Function Filter Set RiemannCover AffineTest ComplexGerms
open Fuchsian.Infinitesimal.Equations (mem_parameterClosure)
open scoped Topology
noncomputable section
variable {T : ModelObj} {q : ℕ} {D : Family T.M.Points q} {j : Fin T.n}
  {σ : ℂ ≃+* ℂ} (H : D.ChartMap j σ) (hj : ∀ t, T.M.rep t j ≠ 0)

theorem ChartMap.fixed_point {x : T.M.Points}
    (h : σ ∘ T.M.chart j (T.M.value x) = T.M.chart j (T.M.value x)) (hj : ∀ t, T.M.rep t j ≠ 0) :
    H.act x = x :=
  congrArg T.M.point (ProjectiveModel.eq_of_chart_eq (hj _) (hj _) ((H.chart x).trans h))

def ChartMap.atFixed (x : T.M.Points) (h : H.act x = x) : baseAut (D.X x).w :=
  ⟨σ,(H.mark x).trans (congrArg (fun w => (D.X w).w.val) h), by simpa only [h] using H.puncture x⟩

def ChartFamily.algebraicMap (L : D.ChartFamily j) (hj : ∀ t, T.M.rep t j ≠ 0)
    (ht : T.M.StableOverAlgebraics) (τ : ArithmeticAut) : D.ChartMap j τ.toRingEquiv where
  act x := T.M.point (ht.act τ (T.M.value x))
  chart x := (ht.chart_act τ (hj _)).2
  puncture x t := by
    have he := (ht.chart_act τ (hj (T.M.value x))).2
    have h := Moments.deleted_map_iff L.sites (T.M.chart j (T.M.value x)) τ.toRingEquiv t
    change T.M.chart j (T.M.value (T.M.point (ht.act τ (T.M.value x)))) = τ.toRingEquiv ∘ _ at he
    rwa [←he, L.poles, L.poles] at h
  mark x := by
    rw [←L.marks,←L.marks]
    change τ (L.sectionValue _) = L.sectionValue (T.M.chart j (ht.act τ (T.M.value x)))
    rw [(ht.chart_act τ (hj _)).2, L.stable]

include H in
theorem ChartMap.generic_lift (H' : D.ChartMap j σ.symm) (x : T.M.Points)
    (hj : ∀ t, T.M.rep t j ≠ 0) (hx : T.M.arithmeticClosure {T.M.value x} = univ) :
    ∃ τ : ℂ ≃+* ℂ, τ ∘ T.M.chart j (T.M.value x) = T.M.chart j (T.M.value x) ∧
      ∀ a, IsAlgebraic ℚ a → τ a = σ a := by
  let v := T.M.chart j (T.M.value x)
  have g := (generic_chart T j (hj _) hx).2
  have hb (y : T.M.Points) : T.M.chart j (T.M.value y) ∈ affineParameters T j := ⟨_, hj _, rfl⟩
  have h₁ : Specialization.Specializes v (σ ∘ v) := mem_parameterClosure.mp
    (fun p ha hp => g p ha hp _ ((H.chart x) ▸ hb (H.act x)))
  have h₂ : Specialization.Specializes (σ ∘ v) v := by
    apply mem_parameterClosure.mp
    intro p ha he
    rw [RationalEquations.eval_comp_aut] at he
    have hz := σ.injective (he.trans (map_zero σ).symm)
    let f := p.map σ.symm.toRingHom
    have hf (i) : IsAlgebraic ℚ (f.coeff i) := by
      rw [show f.coeff i = σ.symm (p.coeff i) from MvPolynomial.coeff_map ..]
      exact ((ha i).isIntegral.map σ.symm.toRingHom.toRatAlgHom).isAlgebraic
    have h := g f hf hz _ ((H'.chart x) ▸ hb (H'.act x))
    have eq : σ ∘ (σ.symm ∘ v) = v := funext fun i => σ.apply_symm_apply _
    rw [←eq, RationalEquations.eval_comp_aut]
    exact (congrArg σ h).trans (map_zero σ)
  obtain ⟨τ, hτ⟩ := Specialization.exists_arithmeticAut h₂ h₁
  exact ⟨σ.trans τ.toRingEquiv, hτ, fun a ha => τ.fix (ha.isIntegral.map σ.toRingHom.toRatAlgHom).isAlgebraic⟩

end
end ZilberPink.Energy.Characters.Family

/-!
## Field automorphisms acting on the pointed family

The chart equations have finitely many complex parameters. A field
automorphism fixing finitely many algebraic numbers factors as a
map fixing those complex parameters followed by a map fixing every
algebraic number. Each factor acts on the pointed family
-/

namespace ZilberPink.Energy.Characters.Family
open Coordinates Function RiemannCover
noncomputable section

variable {T : ModelObj} {q : ℕ} {D : Family T.M.Points q} {j : Fin T.n}

def ChartMap.trans {σ τ : ℂ ≃+* ℂ} (H : D.ChartMap j σ) (J : D.ChartMap j τ) :
    D.ChartMap j (σ.trans τ) where
  act x := J.act (H.act x)
  chart x := (J.chart _).trans (congrArg (τ ∘ ·) (H.chart x))
  puncture x t := (H.puncture x t).trans (J.puncture _ _)
  mark x := (congrArg τ (H.mark x)).trans (J.mark _)

theorem ChartFamily.algebraic_parameters (L : D.ChartFamily j) (hj : ∀ t, T.M.rep t j ≠ 0)
    (ht : T.M.StableOverAlgebraics) :
    ∃ S : Finset ℂ, (∀ c ∈ S, IsAlgebraic ℚ c) ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) → Nonempty (D.ChartMap j σ) := by
  classical
  let b : PathCover.punctured ∅ := ⟨0, by simp [PathCover.punctured]⟩
  let y := T.M.point (Classical.arbitrary T.X)
  obtain ⟨E, hE⟩ := L.eventual_map b hj y y
  obtain ⟨S, hS, h⟩ := Specialization.algebraic_parameters E
  refine ⟨S, hS, fun σ hs => ?_⟩
  obtain ⟨τ, hτ⟩ := h σ hs
  let t : baseAut b := ⟨σ.trans τ.toRingEquiv.symm, map_zero _, by simp⟩
  have he (c : ℂ) (hc : c ∈ E) : t.val c = c := by
    change τ.symm (σ c) = c
    rw [←hτ c hc, τ.symm_apply_apply]
  obtain ⟨H, _, _⟩ := hE t he
  have hh : t.val.trans τ.toRingEquiv = σ := RingEquiv.ext fun x => τ.apply_symm_apply (σ x)
  rw [←hh]
  exact ⟨H.trans (L.algebraicMap hj ht τ)⟩

end
end ZilberPink.Energy.Characters.Family

/-!
## Stabilizers of chart parameters over a number field
-/

namespace ZilberPink.Energy.Characters.Family
open Function Set RiemannCover Coordinates
noncomputable section
variable {T : ModelObj} {q : ℕ} (D : Family T.M.Points q) (j : Fin T.n)
  (E : IntermediateField ℚ ℂ) (y : T.M.Points)

def ChartOver : Prop :=
  ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ E, σ c = c) → Nonempty (D.ChartMap j σ)

def parameterGroup : Subgroup (baseAut (D.X y).w) where
  carrier := {s | (∀ a ∈ E, s.val a = a) ∧ s.val ∘ T.M.chart j (T.M.value y) = T.M.chart j (T.M.value y)}
  one_mem' := ⟨fun _ _ => rfl, rfl⟩
  mul_mem' {s _} h k :=
    ⟨fun a ha => (congrArg s.val (k.1 a ha)).trans (h.1 a ha),
      funext fun i => (congrArg s.val (congrFun k.2 i)).trans (congrFun h.2 i)⟩
  inv_mem' {s} h := ⟨fun a ha => s.val.symm_apply_eq.mpr (h.1 a ha).symm,
    funext fun i => s.val.symm_apply_eq.mpr (congrFun h.2 i).symm⟩

variable {D j E} (h : D.ChartOver j E) (hj : ∀ t, T.M.rep t j ≠ 0)
include h hj

theorem ChartOver.lift [FiniteDimensional ℚ E] (σ : ℂ ≃+* ℂ) (hs : ∀ c ∈ E, σ c = c)
    (hy : T.M.arithmeticClosure {T.M.value y} = univ ∨ ∀ i, T.M.chart j (T.M.value y) i ∈ E) :
    ∃ s ∈ D.parameterGroup j E y, ∀ a, IsAlgebraic ℚ a → s.val a = σ a := by
  obtain ⟨H⟩ := h σ hs
  rcases hy with hy|hy
  · obtain ⟨K⟩ := h σ.symm (fun c hc => σ.symm_apply_eq.mpr (hs c hc).symm)
    obtain ⟨τ, ht, he⟩ := H.generic_lift K y hj hy
    have hf (c) (hc : c ∈ E) : τ c = c := by
      have ha : IsAlgebraic ℚ c := ((IsIntegral.of_finite ℚ (⟨c, hc⟩ : E)).map E.val).isAlgebraic
      exact (he c ha).trans (hs c hc)
    obtain ⟨V⟩ := h τ hf
    exact ⟨V.atFixed y (V.fixed_point ht hj),⟨hf, ht⟩, he⟩
  have ht : σ ∘ T.M.chart j (T.M.value y) = T.M.chart j (T.M.value y) := funext fun i => hs _ (hy i)
  exact ⟨H.atFixed y (H.fixed_point ht hj),⟨hs, ht⟩, fun _ _ => rfl⟩

end
end ZilberPink.Energy.Characters.Family

/-!
## Comparing field lifts with the same restriction to the algebraic numbers
-/

namespace ZilberPink.Energy.Characters.Family.ChartFamily
open Coordinates Function Filter Set RiemannCover
open scoped Topology
noncomputable section
variable {T : ModelObj} {q : ℕ} {D : Family T.M.Points q} {j : Fin T.n}
    (L : D.ChartFamily j) (hj : ∀ t, T.M.rep t j ≠ 0) (ht : T.M.StableOverAlgebraics)

private theorem difference {σ τ : ℂ ≃+* ℂ} (h : ∀ a, IsAlgebraic ℚ a → σ a = τ a) :
    ∃ φ : ArithmeticAut, ∀ a, φ (σ a) = τ a := by
  let f := σ.symm.trans τ
  have hf (a : algebraicClosure ℚ ℂ) : f a.val = a.val := by
    have ha := ((mem_algebraicClosure_iff.mp a.2).isIntegral.map σ.symm.toRingHom.toRatAlgHom).isAlgebraic
    exact (h _ ha).symm.trans (σ.apply_symm_apply _)
  refine ⟨AlgEquiv.ofRingEquiv (f := f) hf, fun a => ?_⟩
  exact congrArg τ (σ.symm_apply_apply a)

include L hj ht

theorem joined_lifts {σ τ : ℂ ≃+* ℂ} (H : D.ChartMap j σ) (K : D.ChartMap j τ)
    (h : ∀ a, IsAlgebraic ℚ a → σ a = τ a) {d : ℕ} (u : D.Markings d) (hu : D.IsLabeling u) :
    Joined (H.relabel u) (K.relabel u) := by
  obtain ⟨_, n, m, _, x, _, hx, _⟩ := D.compact_labels hj (fun _ => u) u (fun _ => hu) tendsto_const_nhds
  subst u
  rw [H.relabel_sheet x hu, K.relabel_sheet x hu]
  apply joined_sheets hj
  let v := D.coordinates j (d := d) (n := n) (m := m)
  have hv (φ : ArithmeticAut) : MapsTo (fun w => φ ∘ w) (range v) (range v) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(L.algebraicMap hj ht φ).move y,(L.algebraicMap hj ht φ).move_coordinates y⟩
  obtain ⟨φ, hφ⟩ := difference h
  have he : φ ∘ v (H.move x) = v (K.move x) := by
    unfold v
    rw [H.move_coordinates, K.move_coordinates]
    exact funext fun i => hφ _
  change JoinedIn (range v) (v (H.move x)) (v (K.move x))
  rw [←he]
  exact (test_coordinates L hj).joined_conjugate hv (mem_range_self (H.move x)) φ

/-- The two complex lifts need agree only on the algebraic numbers. -/
theorem paired_labels {y z : T.M.Points} {s : baseAut (D.X y).w} {σ : baseAut (D.X z).w}
    (H : D.ChartMap j s.val) (K : D.ChartMap j σ.val) (hy : H.act y = y) (hz : K.act z = z)
    (he : ∀ a, IsAlgebraic ℚ a → s.val a = σ.val a) : D.CarriesLabels y z s σ := by
  intro d f g hf h
  have hg := IsLabeling.joined D (u := ⟨y, f⟩) (v := ⟨z, g⟩) hf h
  obtain ⟨u, hu, eu⟩ := H.fixed_relabeled y hy f hf
  obtain ⟨v, hv, ev⟩ := K.fixed_relabeled z hz g hg
  have hw := H.joined L hj (u := ⟨y, f⟩) (v := ⟨z, g⟩) hf h
  exact ⟨u, v, hu, hv, eu ▸ ev ▸ hw.trans (L.joined_lifts hj ht H K he ⟨z, g⟩ hg)⟩

end
end ZilberPink.Energy.Characters.Family.ChartFamily
