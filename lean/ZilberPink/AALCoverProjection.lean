import ZilberPink.AALNormalization
import ZilberPink.AALSimpleTest
import ZilberPink.AAANormalization
import ZilberPink.ProjectiveDensity

/-!
# Arithmetic finite projections of stable models

Both the projection polynomials and the polynomial whose
zeros are removed from their target have algebraic coefficients.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter PrimeChart PrimeChart.ArithmeticProjection
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}

def CoverProjection.Arithmetic (F : M.CoverProjection d) (hM : M.StableOverAlgebraics) : Prop :=
  Algebraic F.p ∧ (∀ i, Algebraic (F.equations i)) ∧ ∀ σ x, x ∈ F.U → hM.act σ x ∈ F.U

private theorem projection_values (P : Spec n) (E : Fin d → Pol n) [Algebra (Pol d) (Coord P)]
    (he : ∀ p, algebraMap (Pol d) (Coord P) p = coordinateHom P E p) (t : Vec d) (x : Vec n) :
    x ∈ projectionFiber P t ↔ x ∈ PrimeChart.locus P ∧ values E x = t := by
  have hh (g : Coord P →ₐ[ℂ] ℂ) (p : Pol d) :
      g (algebraMap (Pol d) (Coord P) p) = MvPolynomial.eval (values E (g ∘ coords P)) p := by
    rw [he]
    exact (eval_coordMap P g (MvPolynomial.bind₁ E p)).symm.trans
      (MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) _ _ _)
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨mem_locus_coords P g,funext fun i => ?_⟩
    simpa only [MvPolynomial.eval_X] using (hh g (MvPolynomial.X i)).symm.trans (hg _)
  rintro ⟨hx,hxt⟩
  obtain ⟨g,hg⟩ := exists_character P hx
  exact ⟨g,fun p => by rw [hh,hg,hxt],hg⟩

theorem StableOverAlgebraics.exists_coverProjection_in_chart [IrreducibleSpace X] (hM : M.StableOverAlgebraics)
    {j : Fin n} {x : X} (hxj : M.rep x j ≠ 0) :
    ∃ (d : ℕ) (F : M.CoverProjection d), F.j = j ∧ F.Arithmetic hM := by
  classical
  let Y := whole X
  have hj : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0 := ⟨x,mem_univ _,hxj⟩
  let P := M.chartPrime j Y hj
  let T := M.affinePiece j Y
  have hT : Invariant T := by
    rintro σ _ ⟨z,_,hz,rfl⟩
    exact ⟨hM.act σ z,mem_univ _,hM.chart_act σ hz⟩
  have hP (p : Pol n) : p ∈ P.asIdeal ↔ ∀ y ∈ T, MvPolynomial.eval y p = 0 := by
    rw [M.mem_chartPrime]
    exact ⟨by rintro h _ ⟨z,hz,hj,rfl⟩; exact h z hz hj, fun h z hz hj => h _ ⟨z,hz,hj,rfl⟩⟩
  obtain ⟨p,hp,hrec⟩ := M.exists_affinePiece_equation j Y hj
  obtain ⟨d,E,hE,hi,ht⟩ := exists_integral_coordinates P hT hP
  let G := coordinateHom P E
  algebraize [G.toRingHom]
  letI : FaithfulSMul (Pol d) (Coord P) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  letI : Algebra.IsIntegral (Pol d) (Coord P) := ⟨ht⟩
  let g := values E
  have hg : Continuous g := continuous_pi fun i => (E i).continuous_eval
  have hg' := projection_values P E (fun _ => rfl)
  obtain ⟨Q,hQa,hQ,hgood⟩ := exists_simple_open P hT (hT.locus hP) hE hg' hp hrec
  let W := {t : Vec d | MvPolynomial.eval t Q ≠ 0}
  let R := MvPolynomial.bind₁ E Q
  have hR (v : Vec n) : MvPolynomial.eval v R = MvPolynomial.eval (g v) Q :=
    MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) v E Q
  let U := {y | M.rep y j ≠ 0 → MvPolynomial.eval (M.chart j y) R = 0}ᶜ
  have ho : IsOpen U := (M.isClosed_chart_equation j R).isOpen_compl
  have hyj (y : X) (hy : y ∈ U) : M.rep y j ≠ 0 := fun he => hy fun hh => (hh he).elim
  let S := M.value ⁻¹' U
  let c := fun y : S => M.chart j (M.value y.val)
  have hmem (y : S) : c y ∈ projectionFiber P (g (c y)) := by
    refine (hg' _ _).mpr ⟨M.affinePiece_subset j Y hj ⟨_,mem_univ _,hyj _ y.property,rfl⟩,rfl⟩
  have hw (y : S) : g (c y) ∈ W := by
    intro he
    exact y.property fun _ => (hR _).trans he
  let f : S → W := fun y => ⟨g (c y),hw y⟩
  have hc : Continuous c := continuous_iff_continuousAt.mpr fun y =>
    (M.continuousAt_chart (hyj _ y.property)).comp_of_eq continuous_subtype_val.continuousAt rfl
  have hinj : Function.Injective c := fun y z he => Subtype.ext
    (congrArg M.point (eq_of_chart_eq (hyj _ y.property) (hyj _ z.property) he))
  have hn (y : S) (N : Set S) (hN : N ∈ 𝓝 y) : ∃ U ∈ 𝓝 (c y), c ⁻¹' U ⊆ N := by
    rw [nhds_subtype_eq_comap] at hN
    obtain ⟨U,hU,hUN⟩ := mem_comap.mp hN
    obtain ⟨V,hV,hVU⟩ := ((M.eventually_point_iff (M.value y.val) (· ∈ U)).mp hU).in_chart (hyj _ y.property)
    exact ⟨V,hV,fun z hz => hUN (hVU _ (hyj _ z.property) hz)⟩
  have hf : Continuous f := (hg.comp hc).subtype_mk _
  have he (t : W) : c '' (f ⁻¹' {t}) = projectionFiber P t.val := by
    ext v
    constructor
    · rintro ⟨y,hy,rfl⟩
      change f y = t at hy
      rw [← hy]
      exact hmem y
    intro hv
    obtain ⟨hl,hv'⟩ := (hg' _ _).mp hv
    obtain ⟨y,_,hy,he⟩ := (hgood _ t.property v hl hv').1
    have hm : y ∈ U := by
      intro hn
      exact t.property (hv' ▸ (hR v).symm.trans (he ▸ hn hy))
    let z : S := ⟨M.point y,hm⟩
    have hz : c z = v := he
    refine ⟨z,Subtype.ext ?_,hz⟩
    exact (congrArg g hz).trans ((hg' _ _).mp hv).2
  have hs (t : W) (v : Vec n) (hv : v ∈ projectionFiber P t.val) :=
    simple_local_form P hg' (hgood _ t.property) hv
  have h := covering_of_projection P hc hinj hn hf he (fun t v hv => by
    obtain ⟨b,_,V,hV,hh⟩ := hs t v hv
    exact ⟨V,hV,hh.mono fun _ hu _ hx _ hy => (hu _ hx).trans (hu _ hy).symm⟩)
  obtain ⟨t,ht⟩ := (frequently_eval_ne hQ 0).exists
  obtain ⟨y,_⟩ := h.2.1 ⟨t,ht⟩
  have hm (i : Fin n) : ∃ q : Polynomial (Pol d), q.Monic ∧
      ∀ u, q.eval₂ (MvPolynomial.eval (f u).val) (c u i) = 0 := by
    refine ⟨minpoly (Pol d) (coords P i),minpoly.monic (Algebra.IsIntegral.isIntegral _),fun u => ?_⟩
    obtain ⟨k,hk,he⟩ := hmem u
    exact (congrArg (fun w => (minpoly (Pol d) (coords P i)).eval₂ (MvPolynomial.eval (f u).val) (w i))
      he.symm).trans (hk.root _)
  have hf' (u : S) : ∃ b : Vec d → Vec n, AnalyticAt ℂ b (f u).val ∧
      ∀ᶠ z in 𝓝 u, c z = b (f z).val := by
    obtain ⟨b,hb,V,hV,hl⟩ := hs (f u) (c u) (hmem u)
    refine ⟨b,hb,?_⟩
    filter_upwards [hc.continuousAt hV,((continuous_subtype_val.comp hf).tendsto u).eventually hl] with z hz hh
    exact hh _ ⟨hmem z,hz⟩
  have hgraph (t : W) (v : Vec n) : (∃ y, f y = t ∧ c y = v) ↔
      v ∈ PrimeChart.locus P ∧ ∀ i, MvPolynomial.eval v (E i) = t.val i := by
    refine (Set.ext_iff.mp (he t) v).trans ((hg' _ _).trans (and_congr_right fun _ => funext_iff))
  let F : M.CoverProjection d := ⟨U,ho,⟨M.value y.val,y.property⟩,Q,hQ,j,hyj,f,h.1,h.2.1,h.2.2,
    E,fun _ _ => rfl,P.asIdeal,hgraph,hm,hf'⟩
  refine ⟨d,F,rfl,hQa,hE,?_⟩
  intro σ z hz hn
  obtain ⟨hj',hch⟩ := hM.chart_act σ (hyj z hz)
  have hv := hn hj'
  change MvPolynomial.eval (M.chart j (hM.act σ z)) R = 0 at hv
  rw [hch,eval_arithmetic σ _ (Chow.algebraic_bind₁ hQa hE),map_eq_zero] at hv
  exact hz fun _ => hv

theorem StableOverAlgebraics.exists_coverProjection [IrreducibleSpace X] (hM : M.StableOverAlgebraics) :
    ∃ (d : ℕ) (F : M.CoverProjection d), F.Arithmetic hM := by
  obtain ⟨x,_⟩ := (whole X).isIrreducible.nonempty
  obtain ⟨j,hxj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! he
    exact M.nonzero x (funext he)
  obtain ⟨d,F,_,hF⟩ := hM.exists_coverProjection_in_chart hxj
  exact ⟨d,F,hF⟩

end ZilberPink.Coordinates.ProjectiveModel
