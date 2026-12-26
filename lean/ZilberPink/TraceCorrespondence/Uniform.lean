import ZilberPink.TraceCorrespondence.MarkedAction
import ZilberPink.ModularOrbits.FieldOrbits
import ZilberPink.ArithmeticTraceBound
import ZilberPink.ArithmeticTraceFixed

/-!
# Changing the field of a marked line
-/

namespace ZilberPink.RiemannCover
open PathCover Coordinates Set ConjugateCount Arithmetic Filter
noncomputable section
variable {P : Finset ℂ} (x : punctured P)

private def fixesNumbers (s : Finset ℂ) : Subgroup (baseAut x) where
  carrier := {σ | ∀ t ∈ s, σ.val t = t}
  one_mem' := fun _ _ => rfl
  mul_mem' {σ _} h k := fun t ht => (congrArg σ.val (k t ht)).trans (h t ht)
  inv_mem' {σ} h := fun t ht => σ.val.injective ((σ.val.apply_symm_apply t).trans (h t ht).symm)

private abbrev pointwise := fixesNumbers x P

private theorem pointwise_index : (pointwise x).FiniteIndex := by
  classical
  let f (u : baseAut x ⧸ pointwise x) (a : P) : P :=
    ⟨u.out.val a.val,(u.out.property.2 a.val).mp a.property⟩
  have hi : Function.Injective f := by
    intro u v h
    have hv : u.out⁻¹ * v.out ∈ pointwise x := by
      intro a ha
      have he : u.out.val a = v.out.val a := congrArg Subtype.val (congrFun h ⟨a,ha⟩)
      change u.out.val.symm (v.out.val a) = a
      rw [←he,u.out.val.symm_apply_apply]
    exact (Quotient.out_eq u).symm.trans ((QuotientGroup.eq.mpr hv).trans (Quotient.out_eq v))
  haveI := Finite.of_injective f hi
  exact Subgroup.finiteIndex_of_finite_quotient
private theorem pointwise_field (σ : pointwise x) (t : ℂ) (ht : t ∈ markField x) : σ.val.val t = t := by
  refine IntermediateField.adjoin_induction ℚ (p:=fun a _ => σ.val.val a = a) ?_ ?_ ?_ ?_ ?_ ht
  · rintro u (rfl|hu)
    · exact σ.val.property.1
    exact σ.property u hu
  · exact σ.val.val.toRingHom.toRatAlgHom.commutes
  · rintro u v _ _ hu hv
    rw [map_add,hu,hv]
  · rintro u _ hu
    rw [map_inv₀,hu]
  rintro u v _ _ hu hv
  rw [map_mul,hu,hv]

local notation "K" => markField x
local notation "E" => algebraicClosure (markField x) ℂ

theorem same_action_on_closure (σ τ : baseAut x)
    (he : ∀ c : E, σ.val c.val = τ.val c.val) : profiniteAction x σ = profiniteAction x τ := by
  have hp := action_one_of_fixing (σ⁻¹*τ) (fun c => σ.val.injective ((σ.val.apply_symm_apply _).trans (he c).symm))
  rwa [map_mul,map_inv,inv_mul_eq_one] at hp


/-- Adjoining finitely many numbers algebraic over the field of the
marked line leaves a finite-index subgroup of its automorphisms. -/
private theorem fixesNumbers_index (s : Finset ℂ) (hs : ∀ a ∈ s, IsAlgebraic K a) :
    (fixesNumbers x (P ∪ s)).FiniteIndex := by
  classical
  let H := fixesNumbers x (P ∪ s)
  let B := pointwise x
  have hb : H ≤ B := fun _ h t ht => h t (Finset.mem_union_left _ ht)
  let J := H.subgroupOf B
  let f (u : B ⧸ J) (t : s) := u.out.val.val t.val
  have hr : (range f).Finite := by
    apply (Set.Finite.pi' (fun t : s => scalarOrbit_finite K (hs t t.property))).subset
    rintro _ ⟨u,rfl⟩ t
    exact ⟨u.out.val.val,pointwise_field x u.out,rfl⟩
  have hi : Function.Injective f := by
    intro u v h
    have hv : u.out⁻¹*v.out ∈ J := by
      intro a ha
      rcases Finset.mem_union.mp ha with hb|hs'
      · exact (u.out⁻¹*v.out).property a hb
      have he : u.out.val.val a = v.out.val.val a := congrFun h ⟨a,hs'⟩
      change u.out.val.val.symm (v.out.val.val a) = a
      rw [←he,RingEquiv.symm_apply_apply]
    exact (Quotient.out_eq u).symm.trans ((QuotientGroup.eq.mpr hv).trans (Quotient.out_eq v))
  haveI := hr.to_subtype
  haveI := Finite.of_injective (fun u => (⟨f u,mem_range_self u⟩ : range f))
    (fun _ _ h => hi (congrArg Subtype.val h))
  have hi' := Subgroup.finiteIndex_of_finite_quotient (H:=J)
  refine ⟨?_⟩
  change H.index ≠ 0
  rw [←Subgroup.relIndex_mul_index hb]
  exact mul_ne_zero hi'.index_ne_zero (pointwise_index x).index_ne_zero

/-- The pointwise stabilizer of a field extending the field of a marked line. -/
def fixesField (F : IntermediateField K ℂ) : Subgroup (baseAut x) where
  carrier := {σ | ∀ t ∈ F, σ.val t = t}
  one_mem' := fun _ _ => rfl
  mul_mem' {σ _} h k := fun t ht => (congrArg σ.val (k t ht)).trans (h t ht)
  inv_mem' {σ} h := fun t ht => σ.val.injective ((σ.val.apply_symm_apply t).trans (h t ht).symm)

theorem exists_parameter_field (s : Finset ℂ) :
    ∃ F : IntermediateField K ℂ, FiniteDimensional K F ∧ (fixesField x F).FiniteIndex ∧
      ∀ σ ∈ fixesField x F, ∃ τ : baseAut x, (∀ c ∈ s, τ.val c = c) ∧
        profiniteAction x σ = profiniteAction x τ := by
  haveI := countable_markField x
  obtain ⟨D,hD,hfix⟩ := relative_tuple K (insert x.val P ∪ s)
  let F := IntermediateField.adjoin K (D : Set ℂ)
  haveI : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin (fun t ht => (hD t ht).isIntegral)
  haveI := fixesNumbers_index x D hD
  have hb : fixesNumbers x (P ∪ D) ≤ fixesField x F := by
    intro σ h t ht
    let ρ : pointwise x := ⟨σ,fun t ht => h t (Finset.mem_union_left _ ht)⟩
    refine IntermediateField.adjoin_induction K (p:=fun a _ => σ.val a = a) ?_ ?_ ?_ ?_ ?_ ht
    · exact fun a ha => h a (Finset.mem_union_right _ ha)
    · exact fun a => pointwise_field x ρ a.val a.property
    · rintro u v _ _ hu hv
      rw [map_add,hu,hv]
    · rintro u _ hu
      rw [map_inv₀,hu]
    rintro u v _ _ hu hv
    rw [map_mul,hu,hv]
  refine ⟨F,inferInstance,Subgroup.finiteIndex_of_le hb,fun σ hσ => ?_⟩
  obtain ⟨τ,hτ,he⟩ := hfix σ.val (fun t => hσ _ (F.algebraMap_mem t))
    (fun t ht => hσ t (IntermediateField.subset_adjoin _ _ ht))
  let u : baseAut x := ⟨τ,baseAut_of_fixing fun _ h => hτ _ (Finset.mem_union_left _ h)⟩
  exact ⟨u,fun _ h => hτ _ (Finset.mem_union_right _ h),same_action_on_closure x _ _ (fun c => (he c).symm)⟩

theorem finite_of_parameters {T : Type} (χ : Completed x → T) (s : Finset ℂ)
    (hs : ∀ σ : baseAut x, (∀ z ∈ s, σ.val z = z) → ∀ a, χ (profiniteAction x σ a) = χ a) :
    (traceOrbit (profiniteAction x) χ).Finite := by
  obtain ⟨F,_,hf,hh⟩ := exists_parameter_field x s
  haveI := hf
  refine (finite_trace_of_fixed _ _ (fixesField x F) ?_).1
  intro σ hσ
  obtain ⟨τ,hτ,he⟩ := hh σ hσ
  rw [he]
  exact hs τ hτ

end
end ZilberPink.RiemannCover

/-!
## Common parameters for finite trace orbits

For a fixed mark and rank bound the modulus-four substitution kernels
admit one finite set of complex parameters. Its pointwise stabilizer
fixes every trace character in these ranks whose orbit is finite.
-/

namespace ZilberPink.RiemannCover
open Coordinates AffineLine Arithmetic Trace
noncomputable section
variable {P : Finset ℂ} (x : Space P)

private theorem block_parameters (k : ℕ) :
    ∃ D : Finset ℂ, ∀ σ : baseAut (planePoint x), (∀ c ∈ D, σ.val c = c) →
      σ ∈ substitutionKernel (complexAction x) (continuous_complexAction x) (FourBlocks (Fin k)) := by
  let H := FourBlocks (Fin k)
  obtain ⟨N, _, _, ⟨D, hD⟩, hN⟩ := finite_probe_kernel (MonoidHom.id (baseAut (planePoint x))) Hˣ
  refine ⟨D, fun σ hs => ?_⟩
  have h := (hN σ⁻¹).mp (N.inv_mem (hD σ hs))
  change substitutions (complexAction x) (continuous_complexAction x) σ = 1
  apply Equiv.ext
  intro ρ
  apply Subtype.ext
  apply MonoidHom.ext
  intro a
  let f := ρ.val.comp (planeEquiv x).symm.toMonoidHom
  have hc : Continuous f := ρ.property.comp (planeEquiv_symm_continuous x)
  have hu : Continuous f.toHomUnits := Units.continuous_iff.mpr ⟨hc, hc.comp continuous_inv⟩
  have he := congrArg Units.val (h f.toHomUnits hu (planeEquiv x a))
  change ρ.val (complexAction x σ⁻¹ a) = ρ.val ((planeEquiv x).symm (planeEquiv x a)) at he
  rwa [MulEquiv.symm_apply_apply] at he

theorem uniform_parameters (R : ℕ) :
    ∃ s : Finset ℂ, ∀ σ : baseAut (planePoint x), (∀ c ∈ s, σ.val c = c) →
      ∀ r ≤ R, ∀ V : Variation (model P) r,
        (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).Finite →
        ∀ a, matrixTrace (V.dyadicPi x) (complexAction x σ a) = matrixTrace (V.dyadicPi x) a := by
  classical
  choose D hD using fun k : Fin (R*R+1) => block_parameters x k.val
  refine ⟨Finset.univ.biUnion D, fun σ hs r hr V h => ?_⟩
  apply V.traceKernel_fixes (smooth P) (complexAction x) (continuous_complexAction x) hr h
  exact Subgroup.mem_iInf.mpr fun k => hD k σ (fun c hc => hs c
    (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hc⟩))

end
end ZilberPink.RiemannCover

/-!
## One finite extension for all finite orbits of bounded rank

The field is relative to the punctures and the mark. The criterion
assumes a finite orbit before asserting invariance or a bound.
-/

namespace ZilberPink.RiemannCover
open PathCover Coordinates AffineLine Arithmetic
noncomputable section
variable {P : Finset ℂ} (x : Space P)
local notation "K" => markField (planePoint x)

theorem uniform_complex_field (R : ℕ) :
    ∃ F : IntermediateField K ℂ, FiniteDimensional K F ∧
      let H := fixesField (planePoint x) F
      H.FiniteIndex ∧ ∀ r ≤ R, ∀ V : Variation (model P) r,
        let χ := matrixTrace (V.dyadicPi x)
        (traceOrbit (complexAction x) χ).Finite →
          (∀ σ ∈ H, ∀ a, χ (complexAction x σ a) = χ a) ∧
            (traceOrbit (complexAction x) χ).ncard ≤ H.index := by
  obtain ⟨s,hs⟩ := uniform_parameters x R
  obtain ⟨F,hF,hi,h⟩ := exists_parameter_field (planePoint x) s
  haveI := hi
  refine ⟨F,hF,hi,fun r hr V ht => ?_⟩
  let H := fixesField (planePoint x) F
  have hfix (σ) (hσ : σ ∈ H) (a) :
      matrixTrace (V.dyadicPi x) (complexAction x σ a) = matrixTrace (V.dyadicPi x) a := by
    obtain ⟨τ,hτ,he⟩ := h σ hσ
    have hm : complexAction x σ = complexAction x τ := congrArg (MulAut.congr (planeEquiv x).symm) he
    rw [hm]
    exact hs τ hτ _ hr V ht a
  exact ⟨hfix,(finite_trace_of_fixed _ _ H hfix).2⟩

end
end ZilberPink.RiemannCover
