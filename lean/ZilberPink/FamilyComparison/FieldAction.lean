import ZilberPink.GaloisMarkCharacter
import ZilberPink.TraceCorrespondence.Relative

/-!
# Compactness of the actions fixing specified parameters

Agreement after projection to each finite quotient gives a single action on the
completion. Finiteness of the restricted trace orbit is independent of the mark.
-/

/-!
## A single automorphism realizing all finite quotients

The possible restrictions to the marked algebraic closure form a compact
set even when the extra parameters are transcendental. Only this compact
image is needed. No topology on the complex field automorphisms is used
-/

namespace ZilberPink.RiemannCover
open PathCover Coordinates Trace Set Function Filter
open scoped Topology
open private restrict_mark from ZilberPink.TraceCorrespondence.Relative
open private free from ZilberPink.TraceCorrespondence.Relative
noncomputable section
variable {P : Finset ℂ} (b : punctured P)

private def liftsFixing (Z : Finset ℂ) : Set (MarkGal b) :=
  {g | ∃ σ : baseAut b, ExtendsMark b σ.val g ∧ ∀ c ∈ Z, σ.val c = c}

private theorem closed_liftsFixing (Z : Finset ℂ) : IsClosed (liftsFixing b Z) := by
  let K := markField b
  let L := algebraicClosure K ℂ
  haveI : Countable L := countable_markClosure b
  haveI : Module.IsTorsionFree K L := free K L
  haveI : IsAlgClosure K L := algebraicClosure.isAlgClosure K ℂ
  obtain ⟨A, hA⟩ := tuple_lift L Z
  have h : ∀ᶠ k in 𝓝 (1 : MarkGal b), ∀ c ∈ A, k c = c := by
    refine (eventually_all_finite A.finite_toSet).mpr fun c _ => ?_
    exact (stabilizer_isOpen_of_isIntegral («K»:=K) c).mem_nhds rfl
  refine isClosed_of_closure_subset fun g hg => ?_
  have ht : Tendsto (fun k : MarkGal b => g * k⁻¹) (𝓝 g) (𝓝 1) := by
    have hv : Continuous (fun k : MarkGal b => g * k⁻¹) := continuous_const.mul continuous_inv
    simpa only [mul_inv_cancel] using hv.tendsto g
  obtain ⟨k, hk, σ, he, hs⟩ := mem_closure_iff_nhds.mp hg _ (ht.eventually h)
  obtain ⟨τ, ht, hτ⟩ := hA (g*k⁻¹).toRingEquiv hk
  have h' : ExtendsMark b τ (g*k⁻¹) := hτ
  let T : baseAut b := ⟨τ, h'.base⟩
  refine ⟨T * σ, ?_, fun c hc => (congrArg τ (hs c hc)).trans (ht c hc)⟩
  intro c
  change τ (σ.val c.val) = _
  rw [he, h']
  change ((g*k⁻¹*k) c).val = _
  rw [inv_mul_cancel_right]

def fixesParameters (Z : Finset ℂ) (σ : baseAut b) : Prop :=
  (∀ c ∈ Z, σ.val c = c) ∧ ∀ c : algebraicClosure ℚ ℂ, σ.val c.val = c.val

/-- All lifts of a marked Galois automorphism agree on algebraic numbers. -/
private theorem lift_parameters (Z : Finset ℂ) {g : MarkGal b}
    (h : ∀ c : algebraicClosure ℚ ℂ, g ∈ liftsFixing b (insert c.val Z)) :
    ∃ σ : baseAut b, ExtendsMark b σ.val g ∧ fixesParameters b Z σ := by
  obtain ⟨σ, he, hσ⟩ := h 0
  refine ⟨σ, he, fun c hc => hσ c (Finset.mem_insert_of_mem hc), fun c => ?_⟩
  obtain ⟨τ, ht, hτ⟩ := h c
  have hc : IsIntegral (markField b) c.val := (mem_algebraicClosure_iff.mp c.property).isIntegral.tower_top
  let d : algebraicClosure (markField b) ℂ := ⟨c.val, mem_algebraicClosure_iff.mpr hc.isAlgebraic⟩
  exact ((he d).trans (ht d).symm).trans (hτ c.val (Finset.mem_insert_self ..))

end
end ZilberPink.RiemannCover

/-!
## The action of field automorphisms fixing the parameters has compact image
-/

namespace ZilberPink.RiemannCover
open PathCover Coordinates Trace Set Function Filter
open scoped Topology
open private restrict_mark from ZilberPink.TraceCorrespondence.Relative
noncomputable section
variable {P : Finset ℂ} (b : punctured P)

/-- The action on the completion induced by automorphisms fixing the
specified parameters and all algebraic numbers. -/
def coefficientActions (Z : Finset ℂ) : Set (Completed b → Completed b) :=
  {f | ∃ σ : baseAut b, fixesParameters b Z σ ∧ f = profiniteAction b σ}

set_option maxHeartbeats 650000 in
theorem compact_coefficientActions (Z : Finset ℂ) (hZ : P ⊆ Z) : IsCompact (coefficientActions b Z) := by
  haveI := compact_markGal b
  let S := ⋂ c : algebraicClosure ℚ ℂ, liftsFixing b (insert c.val Z)
  have hs : IsCompact S := (isClosed_iInter fun c : algebraicClosure ℚ ℂ =>
    closed_liftsFixing b (insert c.val Z)).isCompact
  let F (g : MarkGal b) (a : Completed b) := markAction b g a
  have hf : Continuous F := continuous_pi fun a =>
    (markAction_continuous b).comp (continuous_id.prodMk continuous_const)
  suffices he : coefficientActions b Z = F '' S by rw [he];exact hs.image hf
  ext v
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨g, hg⟩ := restrict_mark b ⟨σ, fun c hc => hσ.1 c (hZ hc)⟩
    refine ⟨g, mem_iInter.mpr fun c => ⟨σ, hg, ?_⟩, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hσ.2 c
      exact hσ.1 t ht
    simp only [F, markAction_eq b g σ hg]
  rintro ⟨g, hg, rfl⟩
  obtain ⟨σ, he, hσ⟩ := lift_parameters b Z (mem_iInter.mp hg)
  exact ⟨σ, hσ, by simp only [F, markAction_eq b g σ he]⟩

/-- Agreement on all ordinary loops in each finite quotient implies
approximation on the entire completion. -/
theorem closure_of_quotients {A : Set (Completed b → Completed b)} {f : Completed b → Completed b}
    (hf : Continuous f) (h : ∀ N : FiniteIndexNormalSubgroup (Loops b), ∃ g ∈ A, Continuous g ∧
      ∀ a, (f (eta _ a)).val N = (g (eta _ a)).val N) : f ∈ closure A := by
  haveI : Nonempty (FiniteIndexNormalSubgroup (Loops b)) := ⟨.ofSubgroup ⊤⟩
  choose g hg hc he using h
  have ht : Tendsto g atBot (𝓝 f) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun N => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot N] with M hM
    let i := CategoryTheory.homOfLE hM
    let p := ((ProfiniteGrp.limitCone (ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of (Loops b)))).π.app M).hom
    have hp : (f a).val M = (g M a).val M := completed_ext (p.continuous_toFun.comp hf)
      (p.continuous_toFun.comp (hc M)) (he M) a
    change (f a).val N = (g M a).val N
    rw [←(f a).property i,←(g M a).property i, hp]
  exact mem_closure_of_tendsto ht (.of_forall hg)

theorem whole_action (α : Loops b →* Loops b) (Z : Finset ℂ) (hZ : P ⊆ Z)
    (h : ∀ N : FiniteIndexNormalSubgroup (Loops b), ∃ σ : baseAut b, fixesParameters b Z σ ∧
      ∀ a, (eta _ (α a)).val N = (profiniteAction b σ (eta _ a)).val N) :
    ∃ σ : baseAut b, fixesParameters b Z σ ∧ ∀ a, profiniteAction b σ a = completedMap α a := by
  have ha : ⇑(completedMap α) ∈ closure (coefficientActions b Z) := by
    apply closure_of_quotients b (completedMap_continuous α)
    intro N
    obtain ⟨σ, hσ, he⟩ := h N
    exact ⟨profiniteAction b σ,⟨σ, hσ, rfl⟩, continuous_profiniteAction b σ, by simpa only [completedMap_eta] using he⟩
  rw [(compact_coefficientActions b Z hZ).isClosed.closure_eq] at ha
  obtain ⟨σ, hσ, he⟩ := ha
  exact ⟨σ, hσ, congrFun he.symm⟩

end
end ZilberPink.RiemannCover

/-!
## Changing the mark while fixing punctures and algebraic numbers

After passing to a subgroup of finite index, an automorphism at the
second mark has a lift fixing both marks and agreeing on the entire
relative algebraic closure. Changing the mark then only conjugates
the completed loops, which does not affect their traces
-/

namespace ZilberPink.RiemannCover
open Function Set PathCover Coordinates AffineLine Arithmetic
open private pointwise pointwise_field fixesNumbers fixesNumbers_index from ZilberPink.TraceCorrespondence.Uniform
noncomputable section
variable {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r) (x y : punctured P)

def coefficientOrbit := (fun f => character V x ∘ f) '' coefficientActions x P

private def coefficientGroup : Subgroup (baseAut x) where
  carrier := {σ | fixesParameters x P σ}
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' {σ _} h k := ⟨fun t ht => (congrArg σ.val (k.1 t ht)).trans (h.1 t ht),
    fun c => (congrArg σ.val (k.2 c)).trans (h.2 c)⟩
  inv_mem' {σ} h := ⟨fun t ht => σ.val.symm_apply_eq.mpr (h.1 t ht).symm,
    fun c => σ.val.symm_apply_eq.mpr (h.2 c).symm⟩

private theorem coefficientOrbit_eq :
    coefficientOrbit V x = traceOrbit ((profiniteAction x).comp (coefficientGroup x).subtype) (character V x) := by
  ext f
  constructor
  · rintro ⟨_,⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨⟨σ, hσ⟩, rfl⟩
  rintro ⟨σ, rfl⟩
  exact ⟨_,⟨σ.val, σ.property, rfl⟩, rfl⟩

theorem finite_coefficient_change (h : (coefficientOrbit V x).Finite) : (coefficientOrbit V y).Finite := by
  haveI := countable_markField y
  obtain ⟨D, hD, hfix⟩ := relative_tuple (markField y) (insert x.val (insert y.val P))
  let A := fixesNumbers y (P ∪ D)
  let B := coefficientGroup y
  let H := A.subgroupOf B
  have hi : H.subtype.range.FiniteIndex := by
    rw [Subgroup.range_subtype]
    have ha : A.relIndex ⊤ ≠ 0 := by rw [Subgroup.relIndex_top_right];exact (fixesNumbers_index y D hD).index_ne_zero
    exact ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le_top) ha⟩
  rw [coefficientOrbit_eq]
  apply (finite_traceOrbit_iff_pull _ _ H.subtype hi).mpr
  letI := pathConnected_punctured P
  let γ := PathConnectedSpace.somePath y x
  refine (h.image (fun f => f ∘ changeCompleted γ)).subset ?_
  rintro _ ⟨σ, rfl⟩
  let s : baseAut y := σ.val.val
  have hs : fixesParameters y P s := σ.val.property
  let u : pointwise y := ⟨s, hs.1⟩
  obtain ⟨τ, hτ, he⟩ := hfix s.val (fun c => pointwise_field y u c.val c.property)
    (fun c hc => σ.property c (Finset.mem_union_right _ hc))
  let β : baseAut y := ⟨τ, baseAut_of_fixing fun _ ht => hτ _ (Finset.mem_insert_of_mem ht)⟩
  let α : baseAut x := ⟨τ, hτ _ (Finset.mem_insert_self ..), β.property.2⟩
  have ha : fixesParameters x P α := by
    refine ⟨fun t ht => hτ t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)), fun c => ?_⟩
    have hc : IsIntegral (markField y) c.val := (mem_algebraicClosure_iff.mp c.property).isIntegral.tower_top
    exact (he ⟨c.val, mem_algebraicClosure_iff.mpr hc.isAlgebraic⟩).trans (hs.2 c)
  obtain ⟨w, hw⟩ := profiniteAction_change γ β α rfl
  refine ⟨_,⟨_,⟨α, ha, rfl⟩, rfl⟩, funext fun a => ?_⟩
  change character V x (profiniteAction x α (changeCompleted γ a)) = character V y (profiniteAction y s a)
  rw [hw, character_conj, character_change, same_action_on_closure y β s he]

end
end ZilberPink.RiemannCover
