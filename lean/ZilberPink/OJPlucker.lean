import ZilberPink.OJModule
import ZilberPink.OWWedge
import ZilberPink.Plucker
import Mathlib.Topology.Instances.Matrix

/-!
# Specialization of the Plücker line of the sampled subspaces

Ordered minors give representatives converging to a nonzero
representative of the jet submodule. Using another basis at
any stage multiplies the representative by a nonzero scalar.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter Set
open scoped Topology

noncomputable section

variable {l r h : ℕ} {a : Fin l → ℂ} {u : ℂ → ℂ} {B : Frame r h}

abbrev PluckerVector (l r h : ℕ) := (Fin (l*h) → Index l r) → ℂ

def plucker (C : Index l h → Space l r) : PluckerVector l r h :=
  wedge C finProdFinEquiv.symm

def Represents (z : PluckerVector l r h) (S : Submodule ℂ (Space l r)) : Prop :=
  ∃ A : Matrix (Index l r) (Fin (l*h)) ℂ, LinearIndependent ℂ A.col ∧
    Submodule.span ℂ (range A.col) = S ∧ Plucker.minors A = z

theorem Represents.ne_zero {z : PluckerVector l r h} {S : Submodule ℂ (Space l r)}
    (hz : Represents z S) : z ≠ 0 := by
  obtain ⟨A,hi,_,rfl⟩ := hz
  exact Plucker.minors_ne_zero hi

theorem Represents.eq_iff {z w : PluckerVector l r h} {S T : Submodule ℂ (Space l r)}
    (hz : Represents z S) (hw : Represents w T) :
    S = T ↔ ∃ c : ℂ, c ≠ 0 ∧ w = c • z := by
  obtain ⟨A,hi,rfl,rfl⟩ := hz
  obtain ⟨C,hj,rfl,rfl⟩ := hw
  exact Plucker.span_eq_iff hi hj

theorem represents_plucker {C : Index l h → Space l r} (hi : LinearIndependent ℂ C) :
    Represents (plucker C) (Submodule.span ℂ (range C)) := by
  let e : Fin (l*h) ≃ Index l h := finProdFinEquiv.symm
  let A : Matrix (Index l r) (Fin (l*h)) ℂ := fun i j => C (e j) i
  refine ⟨A,hi.comp _ e.injective,?_,rfl⟩
  rw [show A.col = C ∘ e from rfl, Set.range_comp, e.surjective.range_eq, Set.image_univ]

theorem continuous_plucker : Continuous (plucker (l := l) (r := r) (h := h)) := by
  apply continuous_pi
  intro t
  change Continuous (fun C : Index l h → Space l r =>
    (Matrix.of fun i j => C (finProdFinEquiv.symm j) (t i)).det)
  apply Continuous.matrix_det
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun C : Index l h → Space l r => C (finProdFinEquiv.symm j) (t i))
  fun_prop

/-- The interpolants span the inverse image of the direct sum
of the steps for all sufficiently small nonzero s. Their
limits form a full independent family of truncated jets. -/
theorem interpolation_basis (ha : Function.Injective a) (hu : Scale u)
    (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0) (hi : LinearIndependent ℂ (B 0).col) :
    (∀ᶠ s in 𝓝[≠] 0, IsUnit (nodes a (u s)).det ∧
      LinearIndependent ℂ (sampledColumn a (u s) s B) ∧
      Submodule.span ℂ (range (sampledColumn a (u s) s B)) = sampledSpace a (u s) s B) ∧
    Tendsto (fun s => sampledColumn a (u s) s B) (𝓝[≠] 0) (𝓝 (column (l := l) B)) ∧
    LinearIndependent ℂ (column (l := l) B) ∧
    Submodule.span ℂ (range (column (l := l) B)) = jetSpace l B := by
  have ht := tendsto_sampledColumn hB ha hu
  have hc := independent_columns (l := l) hB hi
  refine ⟨?_, ht, hc, span_columns hB hi⟩
  filter_upwards [self_mem_nhdsWithin,hu.eventually_ne_zero,ht.eventually hc.eventually] with s hs hu hc
  exact ⟨det_nodes ha hu, hc, span_sampledColumn ha _ hs B⟩

theorem plucker_specialization (ha : Function.Injective a) (hu : Scale u)
    (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0) (hi : LinearIndependent ℂ (B 0).col) :
    (∀ᶠ s in 𝓝[≠] 0, Represents (plucker (sampledColumn a (u s) s B)) (sampledSpace a (u s) s B)) ∧
    Tendsto (fun s => plucker (sampledColumn a (u s) s B)) (𝓝[≠] 0) (𝓝 (plucker (column (l := l) B))) ∧
    Represents (plucker (column (l := l) B)) (jetSpace l B) ∧ plucker (column (l := l) B) ≠ 0 := by
  obtain ⟨hm,ht,hc,he⟩ := interpolation_basis ha hu hB hi
  have hz := represents_plucker hc
  rw [he] at hz
  refine ⟨?_, (continuous_plucker.tendsto _).comp ht, hz, hz.ne_zero⟩
  filter_upwards [hm] with s hs
  rw [← hs.2.2]
  exact represents_plucker hs.2.1

end
end ZilberPink.OrbitDescent.Jet
