import Mathlib.Topology.Ultrafilter
import ZilberPink.AdjointTraceShort
import ZilberPink.TernaryRigidity.Paths

/-!
# From finite trace tests to finite orbits

Automorphisms fix successively larger finite sets of complex parameters.
-/

namespace ZilberPink.RiemannCover
open Filter Function Set PathCover
open scoped Topology
open private fixed_poly from ZilberPink.TraceCorrespondence.Transfer
noncomputable section
variable {P : Finset ℂ} (b : punctured P)

def fixing : Filter (baseAut b) where
  sets := {s | ∃ D : Finset ℂ, ∀ σ : baseAut b, (∀ c ∈ D, σ.val c = c) → σ ∈ s}
  univ_sets := ⟨∅, fun _ _ => mem_univ _⟩
  sets_of_superset hs ht := ⟨hs.choose, fun σ h => ht (hs.choose_spec σ h)⟩
  inter_sets hs ht := ⟨hs.choose ∪ ht.choose, fun σ h =>
    ⟨hs.choose_spec σ (fun _ hi => h _ (Finset.mem_union_left _ hi)),
     ht.choose_spec σ (fun _ hi => h _ (Finset.mem_union_right _ hi))⟩⟩

theorem fixing_one {Q : baseAut b → Prop} (h : ∀ᶠ σ in fixing b, Q σ) : Q 1 :=
  h.choose_spec 1 (fun _ _ => rfl)

theorem tendsto_action_fixing (a : Completed b) :
    Tendsto (fun σ => profiniteAction b σ a) (fixing b) (𝓝 a) := by
  intro U hU
  obtain ⟨V, hV, ho, ha⟩ := mem_nhds_iff.mp hU
  obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (ho.preimage (continuous_const.mul continuous_id : Continuous (fun z => a*z)))
    (show a*1 ∈ V from (mul_one a).symm ▸ ha)
  let ρ := QuotientGroup.mk' K.toSubgroup
  haveI : DiscreteTopology (Completed b ⧸ K.toSubgroup) := QuotientGroup.discreteTopology K.isOpen
  haveI : Finite (Completed b ⧸ K.toSubgroup) := inferInstanceAs (Finite (Completed b ⧸ K.toOpenSubgroup.toSubgroup))
  obtain ⟨D, hD⟩ := probe_parameters ρ QuotientGroup.continuous_mk
  refine ⟨D, fun σ hs => hV ?_⟩
  have h := hK (QuotientGroup.eq.mp (hD σ hs a).symm)
  change a * (a⁻¹ * profiniteAction b σ a) ∈ V at h
  rwa [mul_inv_cancel_left] at h

def DominantPair (q : MvPolynomial (Fin 2) ℂ) (x y : punctured P) : Prop :=
  ∃ H : Subgroup (Loops x), H.FiniteIndex ∧ ∀ g ∈ H, ∃ w : Loops y, Paired q g w

end
end ZilberPink.RiemannCover

namespace ZilberPink.RiemannCover
open Coordinates AffineLine Arithmetic Filter Set PathCover Trace
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r) (z : Space P)
local notation "b" => planePoint z

theorem finite_of_eventual_words
    (h : ∀ g : Loops b, ∀ᶠ σ in fixing b, character V b (profiniteAction b σ (eta _ g)) = character V b (eta _ g)) :
    (traceOrbit (complexAction z) (matrixTrace (V.dyadicPi z))).Finite := by
  obtain ⟨S, hS, hg⟩ := (model P).finite_alphabet (smooth P) ((model P).point z)
  let χ := matrixTrace (V.dyadicPi z)
  have eq (g : (model P).Loops z) : ∀ᶠ σ in fixing b, χ (complexAction z σ (eta _ g)) = χ (eta _ g) := by
    filter_upwards [h (planeLoops z g)] with σ he
    have hh : eta _ (planeLoops z g) = planeEquiv z (eta _ g) := (completedMap_eta _ _).symm
    rw [hh] at he
    change χ (complexAction z σ (eta _ g)) = χ ((planeEquiv z).symm (planeEquiv z (eta _ g))) at he
    rwa [MulEquiv.symm_apply_apply] at he
  have ht : ∀ᶠ σ in fixing b, ∀ a, χ (complexAction z σ a) = χ a := by
    have hp := (eventually_all_finite (Energy.finite_tests hS (2*r^2))).mpr fun g _ => eq g
    filter_upwards [hp] with σ hσ
    let A := (V.dyadicPi z).comp ((complexAction z σ).toMonoidHom.comp (eta _))
    let B := (V.dyadicPi z).comp (eta _)
    exact completed_ext ((V.continuous_matrixTrace z).comp (continuous_complexAction z σ))
      (V.continuous_matrixTrace z) (Energy.trace_eq_of_short A B hg fun w hw hl => hσ _ ⟨w, hw, hl, rfl⟩)
  obtain ⟨D, hD⟩ := ht
  obtain ⟨F, _, hi, hF⟩ := exists_parameter_field b D
  haveI := hi
  refine (finite_trace_of_fixed _ _ (fixesField b F) ?_).1
  intro σ hs
  obtain ⟨τ, hτ, he⟩ := hF σ hs
  have hu : complexAction z σ = complexAction z τ := congrArg (MulAut.congr (planeEquiv z).symm) he
  rw [hu]
  exact hD τ hτ

end
end ZilberPink.RiemannCover
