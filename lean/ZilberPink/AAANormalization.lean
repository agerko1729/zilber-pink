import ZilberPink.AAAProjection
import ZilberPink.AAACovering
import ZilberPink.NPProjection
import ZilberPink.ComplexTopology

/-!
# A dense open finite covering in a projective model

Noether normalization of an affine chart, restricted to a
principal open of the target, gives a finite covering in
the classical topology. The source is a nonempty Zariski
open set. The ambient model need not be smooth.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter PrimeChart
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} (M : ProjectiveModel X n)

/-- Polynomial coordinates of a finite projection, together with the
monic relations and holomorphic inverse germs on its good open. -/
structure CoverProjection (d : ℕ) where
  U : Set X
  openU : IsOpen U
  nonempty : U.Nonempty
  p : Pol d
  ne_zero : p ≠ 0
  j : Fin n
  coord_ne : ∀ x ∈ U, M.rep x j ≠ 0
  proj : ↥(M.value ⁻¹' U) → {t : Vec d // MvPolynomial.eval t p ≠ 0}
  cover : IsCoveringMap proj
  onto : Function.Surjective proj
  finite : ∀ t, (proj ⁻¹' {t}).Finite
  equations : Fin d → Pol n
  eval_proj : ∀ y i, (proj y).val i = MvPolynomial.eval (M.chart j (M.value y.val)) (equations i)
  relations : Set (Pol n)
  graph : ∀ t v, (∃ y, proj y = t ∧ M.chart j (M.value y.val) = v) ↔
    (∀ p ∈ relations, MvPolynomial.eval v p = 0) ∧ ∀ i, MvPolynomial.eval v (equations i) = t.val i
  monic : ∀ i, ∃ q : Polynomial (Pol d), q.Monic ∧
    ∀ y, q.eval₂ (MvPolynomial.eval (proj y).val) (M.chart j (M.value y.val) i) = 0
  local_form : ∀ y, ∃ b : Vec d → Vec n, AnalyticAt ℂ b (proj y).val ∧
    ∀ᶠ z in 𝓝 y, M.chart j (M.value z.val) = b (proj z).val

theorem exists_coverProjection : ∃ d, Nonempty (M.CoverProjection d) := by
  classical
  let Y := whole X
  obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
  obtain ⟨j,hxj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! he
    exact M.nonzero x (funext he)
  have hj : ∃ x ∈ (Y : Set X), M.rep x j ≠ 0 := ⟨x,hx,hxj⟩
  let P := M.chartPrime j Y hj
  obtain ⟨p,hp,hrec⟩ := M.exists_affinePiece_equation j Y hj
  obtain ⟨d,_,F,hi,ht⟩ := exists_integral_inj_algHom_of_quotient P.asIdeal P.isPrime.ne_top
  algebraize [F.toRingHom]
  letI : FaithfulSMul (Pol d) (Coord P) := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  letI : Algebra.IsIntegral (Pol d) (Coord P) := ⟨ht⟩
  obtain ⟨A,hA,ha⟩ := exists_projection_test (d := d) P hp
  obtain ⟨B,hB,hb⟩ := exists_projection_injective_test (d := d) P
  let Q := A * B
  have hQ : Q ≠ 0 := mul_ne_zero hA hB
  let W := {t : Vec d | MvPolynomial.eval t Q ≠ 0}
  have hW (t : W) : MvPolynomial.eval t.val A ≠ 0 ∧ MvPolynomial.eval t.val B ≠ 0 := by
    simpa only [W,mem_setOf_eq,Q,map_mul,mul_ne_zero_iff] using t.property
  obtain ⟨R,hR⟩ := exists_projection_equation P Q
  obtain ⟨g,hg,hg'⟩ := exists_projection_coordinates (d := d) P
  let U := {y | M.rep y j ≠ 0 → MvPolynomial.eval (M.chart j y) R = 0}ᶜ
  have ho : IsOpen U := (M.isClosed_chart_equation j R).isOpen_compl
  have hyj (y : X) (hy : y ∈ U) : M.rep y j ≠ 0 := fun he => hy fun hh => (hh he).elim
  let S := M.value ⁻¹' U
  let c := fun y : S => M.chart j (M.value y.val)
  have hmem (y : S) : c y ∈ projectionFiber P (g (c y)) := by
    refine (hg' _ _).mpr ⟨M.affinePiece_subset j Y hj ⟨_,mem_univ _,hyj _ y.property,rfl⟩,rfl⟩
  have hw (y : S) : g (c y) ∈ W := by
    intro he
    exact y.property fun _ => (hR _ _ (hmem y)).trans he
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
    obtain ⟨hl,hp,_⟩ := ha _ (hW t).1 _ hv
    obtain ⟨y,_,hy,he⟩ := hrec _ hl hp
    have hm : y ∈ U := by
      intro hn
      exact t.property ((hR _ _ hv).symm.trans (he ▸ hn hy))
    let z : S := ⟨M.point y,hm⟩
    have hz : c z = v := he
    refine ⟨z,Subtype.ext ?_,hz⟩
    exact (congrArg g hz).trans ((hg' _ _).mp hv).2
  have h := covering_of_projection P hc hinj hn hf he (fun t => hb _ (hW t).2)
  obtain ⟨t,ht⟩ := (frequently_eval_ne hQ 0).exists
  obtain ⟨y,_⟩ := h.2.1 ⟨t,ht⟩
  choose eq heq using fun i : Fin d => exists_projection_equation P (MvPolynomial.X i)
  refine ⟨d, ⟨⟨U,ho,⟨M.value y.val,y.property⟩,Q,hQ,j,hyj,f,h.1,h.2.1,h.2.2,eq,?_,P.asIdeal,?_,?_,?_⟩⟩⟩
  · exact fun u i => ((heq i _ _ (hmem u)).trans (MvPolynomial.eval_X i)).symm
  · intro t v
    change v ∈ c '' (f ⁻¹' {t}) ↔ v ∈ PrimeChart.locus P ∧ _
    refine (Set.ext_iff.mp (he t) v).trans ?_
    constructor
    · intro hv
      exact ⟨((hg' _ _).mp hv).1, fun i => (heq i _ _ hv).trans (MvPolynomial.eval_X i)⟩
    rintro ⟨hv,hv'⟩
    have hm := (hg' (g v) v).mpr ⟨hv,rfl⟩
    exact (hg' _ _).mpr ⟨hv,funext fun i => ((heq i _ _ hm).trans (MvPolynomial.eval_X i)).symm.trans (hv' i)⟩
  · intro i
    refine ⟨minpoly (Pol d) (coords P i),minpoly.monic (Algebra.IsIntegral.isIntegral _),fun u => ?_⟩
    obtain ⟨k,hk,he⟩ := hmem u
    exact (congrArg (fun w => (minpoly (Pol d) (coords P i)).eval₂ (MvPolynomial.eval (f u).val) (w i))
      he.symm).trans (hk.root _)
  intro u
  obtain ⟨_,_,b,hb',he,hl⟩ := ha _ (hW (f u)).1 _ (hmem u)
  obtain ⟨V,hV,hi⟩ := hb _ (hW (f u)).2 _ (hmem u)
  have hcont := (continuous_subtype_val.comp hf).tendsto u
  have hV' : V ∈ 𝓝 (b (f u).val) := he.symm ▸ hV
  refine ⟨b,hb',?_⟩
  filter_upwards [hc.continuousAt hV, hcont.eventually hi, hcont.eventually hl,
    hcont.eventually (hb'.continuousAt hV')] with z hz hi hl hz'
  exact hi ⟨hmem z,hz⟩ ⟨hl,hz'⟩

theorem exists_finite_covering_projection :
    ∃ (U : Set X) (d : ℕ) (p : MvPolynomial (Fin d) ℂ)
      (f : ↥(M.value ⁻¹' U) → {t : Vec d // MvPolynomial.eval t p ≠ 0}),
      IsOpen U ∧ U.Nonempty ∧ p ≠ 0 ∧ IsCoveringMap f ∧ Function.Surjective f ∧ ∀ t, (f ⁻¹' {t}).Finite := by
  obtain ⟨d,⟨F⟩⟩ := M.exists_coverProjection
  exact ⟨F.U,d,F.p,F.proj,F.openU,F.nonempty,F.ne_zero,F.cover,F.onto,F.finite⟩

end ZilberPink.Coordinates.ProjectiveModel
