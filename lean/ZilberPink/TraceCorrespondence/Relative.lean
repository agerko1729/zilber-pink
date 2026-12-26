import ZilberPink.PropagationRestriction
import ZilberPink.TraceCorrespondence.Ideals
import ZilberPink.TraceCorrespondence.Uniform

/-!
# Continuous action over the field of a fixed complex marked line

The orbit criterion extends the moving adjoint representation to a semidirect product.
-/

/-!
## The Galois group of the field of a complex marked line

Lift automorphisms to the complex field and compare their actions
using the relative algebraic closure. The lifts may be discontinuous
-/

namespace ZilberPink.RiemannCover
open PathCover Coordinates Set Function Filter
open scoped Topology
open private extend_on_basis from ZilberPink.ComplexRational
noncomputable section
variable {P : Finset ℂ} (x : punctured P)

local notation "K" => markField x
local notation "L" => algebraicClosure (markField x) ℂ

abbrev MarkGal := L ≃ₐ[K] L

def ExtendsMark (σ : ℂ ≃+* ℂ) (g : MarkGal x) := ∀ c : L, σ c.val = (g c).val

theorem ExtendsMark.base {σ : ℂ ≃+* ℂ} {g : MarkGal x} (h : ExtendsMark x σ g) :
    σ ∈ baseAut x := by
  apply baseAut_of_fixing
  intro a ha
  let c : K := ⟨a, IntermediateField.subset_adjoin ℚ _ (Finset.mem_insert.mp ha)⟩
  exact (h (algebraMap K L c)).trans (congrArg Subtype.val (g.commutes c))

theorem mark_lift (g : MarkGal x) : ∃ σ : baseAut x, ExtendsMark x σ.val g := by
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis L ℂ
  obtain ⟨σ, hσ⟩ := extend_on_basis hb (MvPolynomial.mapEquiv b g.toRingEquiv)
  have h : ExtendsMark x σ g := by
    intro a
    change σ (algebraMap L ℂ a) = algebraMap L ℂ (g a)
    simpa using hσ (MvPolynomial.C a)
  exact ⟨⟨σ, h.base⟩, h⟩

def markLift (g : MarkGal x) : baseAut x := (mark_lift x g).choose

theorem markLift_spec (g : MarkGal x) : ExtendsMark x (markLift x g).val g := (mark_lift x g).choose_spec

private theorem lift_same (g : MarkGal x) (σ : baseAut x) (h : ExtendsMark x σ.val g) :
    profiniteAction x (markLift x g) = profiniteAction x σ :=
  same_action_on_closure x _ _ (fun c => (markLift_spec x g c).trans (h c).symm)

def markAction : MarkGal x →* MulAut (Completed x) where
  toFun g := profiniteAction x (markLift x g)
  map_one' := (lift_same x 1 1 (fun _ => rfl)).trans (map_one _)
  map_mul' g k := (lift_same x (g*k) (markLift x g * markLift x k)
    (fun c => (congrArg (markLift x g).val (markLift_spec x k c)).trans (markLift_spec x g (k c)))).trans
      (map_mul _ _ _)

theorem markAction_eq (g : MarkGal x) (σ : baseAut x) (h : ExtendsMark x σ.val g) :
    markAction x g = profiniteAction x σ := lift_same x g σ h

private theorem free (A B : Type) [_root_.Field A] [_root_.Field B] [Algebra A B] : Module.IsTorsionFree A B :=
  inferInstance

theorem compact_markGal : CompactSpace (MarkGal x) := by
  let k' := markField x
  let l' := algebraicClosure k' ℂ
  haveI : Module.IsTorsionFree k' l' := free k' l'
  haveI : IsAlgClosure k' l' := algebraicClosure.isAlgClosure k' ℂ
  haveI : IsGalois k' l' := ⟨⟩
  change CompactSpace (l' ≃ₐ[k'] l')
  infer_instance

theorem markAction_continuous :
    Continuous (fun z : MarkGal x × Completed x => markAction x z.1 z.2) := by
  haveI : Countable L := countable_markClosure x
  let k' := markField x
  let l' := algebraicClosure k' ℂ
  haveI : Module.IsTorsionFree k' l' := free k' l'
  haveI : IsAlgClosure k' l' := algebraicClosure.isAlgClosure k' ℂ
  have hP : Presentations P (fun M => ConnectedSpace M.Ω) := by
    intro Ω _ _ _ π S
    obtain ⟨n, F, _⟩ := enough P S
    exact ⟨n, F, show ConnectedSpace Ω from inferInstance⟩
  refine Presentations.continuous_of_turn (P := P) (good := fun M => ConnectedSpace M.Ω) hP fun n M hM u => ?_
  letI := hM
  obtain ⟨D, hD⟩ := M.turn_parameters x
  obtain ⟨A, hA⟩ := tuple_lift L D
  have hv : ∀ᶠ k in 𝓝 (1 : MarkGal x), ∀ a, M.turn x (markAction x k a) = M.turn x a := by
    have ht : ∀ᶠ k in 𝓝 (1 : MarkGal x), ∀ b ∈ A, k b = b := by
      refine (eventually_all_finite A.finite_toSet).mpr fun b _ => ?_
      exact (stabilizer_isOpen_of_isIntegral («K» := k') b).mem_nhds rfl
    filter_upwards [ht] with k hk
    obtain ⟨σ, hs, he⟩ := hA k.toRingEquiv hk
    have hh : ExtendsMark x σ k := he
    rw [markAction_eq x k ⟨σ, hh.base⟩ hh]
    exact hD _ hs
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let g := z.1
  have hs : Tendsto (fun k : MarkGal x => k*g⁻¹) (𝓝 g) (𝓝 1) := by
    simpa only [mul_inv_cancel] using (continuous_mul_const g⁻¹).tendsto g
  have hc : Continuous (fun y : MarkGal x × Completed x => M.turn x (markAction x g y.2) u) :=
    (M.continuous_turn x u).comp ((continuous_profiniteAction x (markLift x g)).comp continuous_snd)
  refine hc.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually (hs.eventually hv)] with t ht
  have h := ht (markAction x g t.2)
  change M.turn x ((markAction x (t.1*g⁻¹) * markAction x g) t.2) = _ at h
  rw [←map_mul, inv_mul_cancel_right] at h
  exact congrArg (fun e : Equiv.Perm (M.layer x) => e u) h

end
end ZilberPink.RiemannCover

namespace ZilberPink.RiemannCover
open PathCover Coordinates Arithmetic
open private pointwise pointwise_index pointwise_field from ZilberPink.TraceCorrespondence.Uniform
noncomputable section
variable {P : Finset ℂ} (x : punctured P)

private theorem restrict_mark (σ : pointwise x) :
    ∃ g : MarkGal x, ExtendsMark x σ.val.val g := by
  let K := markField x
  let L := algebraicClosure K ℂ
  haveI : Module.IsTorsionFree K L := free K L
  haveI : IsAlgClosure K L := algebraicClosure.isAlgClosure K ℂ
  let e : ℂ ≃ₐ[K] ℂ := AlgEquiv.ofRingEquiv (f := σ.val.val) (fun c => pointwise_field x σ c.val c.property)
  exact ⟨e.restrictNormal L, fun c => (e.restrictNormal_commutes L c).symm⟩

theorem finite_markOrbit_iff {T N : Type} [Group N] (f : MulAut (Completed x) →* MulAut N)
    (χ : N → T) :
    (traceOrbit (f.comp (markAction x)) χ).Finite ↔ (traceOrbit (f.comp (profiniteAction x)) χ).Finite := by
  let B := pointwise x
  have hi : B.subtype.range.FiniteIndex := by
    rw [Subgroup.range_subtype]
    exact pointwise_index x
  constructor
  · intro h
    apply (finite_traceOrbit_iff_pull _ _ B.subtype hi).mpr
    refine h.subset ?_
    rintro _ ⟨σ, rfl⟩
    obtain ⟨g, hg⟩ := restrict_mark x σ
    refine ⟨g, ?_⟩
    change χ ∘ f (markAction x g) = χ ∘ f (profiniteAction x σ.val)
    rw [markAction_eq x g σ.val hg]
  intro h
  refine h.subset ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨markLift x g, rfl⟩

end
end ZilberPink.RiemannCover

namespace ZilberPink.Coordinates.AffineLine
open RiemannCover Arithmetic
noncomputable section
variable {P : Finset ℂ} (x : Space P)

def markedAction : MarkGal (planePoint x) →* MulAut ((model P).LoopCompletion x) :=
  (MulAut.congr (planeEquiv x).symm).toMonoidHom.comp (markAction _)

theorem finite_markedOrbit_iff {T : Type} (χ : (model P).LoopCompletion x → T) :
    (traceOrbit (markedAction x) χ).Finite ↔ (traceOrbit (complexAction x) χ).Finite :=
  finite_markOrbit_iff _ _ χ

theorem continuous_markedAction :
    Continuous (fun y : MarkGal (planePoint x) × (model P).LoopCompletion x => markedAction x y.1 y.2) := by
  let F := fun p : MarkGal (planePoint x) × (model P).LoopCompletion x => (p.1, planeEquiv x p.2)
  have hf : Continuous F := continuous_fst.prodMk ((planeEquiv_continuous x).comp continuous_snd)
  have ht := (markAction_continuous (planePoint x)).comp hf
  refine ((planeEquiv_symm_continuous x).comp ht).congr fun p => ?_
  rfl

theorem continuous_markedAction_apply (g : MarkGal (planePoint x)) : Continuous (markedAction x g) :=
  continuous_complexAction x (markLift (planePoint x) g)

end
end ZilberPink.Coordinates.AffineLine

/-!
## The exact adjoint condition over the field of a fixed complex marked line

The group in this statement is the semidirect product for the jointly
continuous action of the relative Galois group. The comparison with
a geometric arithmetic fundamental group remains a separate question
-/

namespace ZilberPink.Coordinates.AffineLine

open Set Function RiemannCover ZilberPink.Arithmetic Trace
noncomputable section

variable {P : Finset ℂ} {x : Space P} {r : ℕ}
    {V : Variation (model P) r} (D : V.MonodromySplit (smooth P) x)

/-- The same adjoint condition as for a projected curve, for the action on the line itself. -/
def HasMarkedAdjoint : Prop :=
  let α := markedAction x
  let σ := CurveAction.geometricRep α (D.moving.variation.dyadicPi x)
  ∃ H : Subgroup (CurveAction.Total α), CurveAction.kernel α ≤ H ∧ H.FiniteIndex ∧
    IsOpen (H : Set (CurveAction.Total α)) ∧
    ∃ A : D.AdjointExtension (insideRep σ H), (∀ C : D.AdjointExtension (insideRep σ H), C = A) ∧
      (∀ v, Continuous (fun g => A.action g v)) ∧
      (∀ g, InClosure ℚ_[2] (range σ) (A.matrixAction g)) ∧
      ∃ L : Submodule ℤ_[2] (Fin D.s → ℚ_[2]), L.FG ∧ Submodule.span ℚ_[2] (L : Set (Fin D.s → ℚ_[2])) = ⊤ ∧
        ∀ g v, v ∈ L → A.action g v ∈ L

theorem hasMarkedAdjoint_iff :
    HasMarkedAdjoint D ↔ (traceOrbit (markedAction x) (matrixTrace (D.moving.variation.dyadicPi x))).Finite := by
  let α := markedAction x
  haveI := compact_markGal (planePoint x)
  haveI := CurveAction.topological α (continuous_markedAction x)
  let W := D.moving.variation
  let σ := CurveAction.geometricRep α (W.dyadicPi x)
  let e := CurveAction.leftEquiv α
  obtain ⟨R, hR⟩ := W.exists_integral_monodromy_matrices x
  have he : range σ = closure (range fun j => (R j).map (Int.castRingHom ℚ_[2])) := by
    change range (W.dyadicPi x ∘ e) = _
    rw [range_comp, e.surjective.range_eq, image_univ, Variation.dyadicPi, Trace.range_dyadic,
      W.integerPi_cast_range _ ℚ_[2] R hR]
  have hσ : Continuous σ := (Trace.dyadic_continuous _).comp (CurveAction.continuous_leftEquiv α)
  exact (D.padic_orbit_iff_geometric R hR σ hσ (subset_closure.trans he.symm.subset) he.subset).symm.trans
    (CurveAction.finite_conj_iff α (W.dyadicPi x))

theorem hasMarkedAdjoint_iff_complex :
    HasMarkedAdjoint D ↔ (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).Finite :=
  (hasMarkedAdjoint_iff D).trans ((D.finite_dyadic_moving_iff (continuous_markedAction_apply x)).trans
    (finite_markedOrbit_iff x _))

end
end ZilberPink.Coordinates.AffineLine
