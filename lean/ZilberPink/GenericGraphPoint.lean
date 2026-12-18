import Mathlib.Algebra.AlgebraicCard
import ZilberPink.ChartSpecialization
import ZilberPink.Generic

/-!
# Generic centers for a base chart and a graph

Simultaneous genericity for the polynomial equations over the algebraic
numbers of two analytic tuples gives dense choices of center. If the base
image is Zariski dense in a subvariety, the arithmetic closure of the
center is its arithmetic envelope. All algebraic polynomial relations of
the second tuple persist after recentering.
-/

namespace ZilberPink.Coordinates

open Set Filter MvPolynomial
open scoped Topology

local notation "K" => algebraicClosure ℚ ℂ
local notation "ι" => algebraMap K ℂ

variable {k n m : ℕ} {I : Type} [Fintype I] {U : Set (Vec k)}
    {g : Vec k → Vec n} {G : Vec k → I → ℂ}

private theorem analytic_eval (hG : AnalyticOnNhd ℂ G U) (p : MvPolynomial I K) :
    AnalyticOnNhd ℝ (fun u => eval₂ ι (G u) p) U := by
  intro u hu
  have h := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (hG u hu)) p
  exact h.restrictScalars

theorem dense_graph_relations (ho : IsOpen U) (hc : IsPreconnected U)
    (hg : AnalyticOnNhd ℂ g U) (hG : AnalyticOnNhd ℂ G U) :
    Dense {u : U | ∀ v ∈ U, Specialization.Specializes (g u) (g v) ∧
      ∀ p : MvPolynomial I K, eval₂ ι (G u) p = 0 → eval₂ ι (G v) p = 0} := by
  haveI : Countable K := ((Algebraic.countable ℚ ℂ).mono
    (show (K : Set ℂ) ⊆ {x | IsAlgebraic ℚ x} from fun _ h => mem_algebraicClosure_iff.mp h)).to_subtype
  let P := MvPolynomial (Fin n) K
  let Q := MvPolynomial I K
  haveI : Countable P := AddMonoidAlgebra.coeff_injective.countable
  haveI : Countable Q := AddMonoidAlgebra.coeff_injective.countable
  let H : P ⊕ Q → Unit → Vec k → ℂ := fun p _ u =>
    p.elim (eval₂ ι (g u)) (eval₂ ι (G u))
  have hH (p : P ⊕ Q) (z : Unit) : AnalyticOnNhd ℝ (H p z) U := by
    rcases p with p | p
    · exact analytic_eval hg p
    · exact analytic_eval hG p
  refine (dense_common_vanishing ho hc H hH).mono ?_
  intro u hu v hv
  exact ⟨fun p hp => hu (.inl p) (fun _ => hp) v hv (), fun p hp => hu (.inr p) (fun _ => hp) v hv ()⟩

/-- On a dense set of parameters, both tuples specialize to their
corresponding values everywhere in the connected analytic patch. -/
theorem dense_specializes {G : Vec k → Vec m} (ho : IsOpen U) (hc : IsPreconnected U)
    (hg : AnalyticOnNhd ℂ g U) (hG : AnalyticOnNhd ℂ G U) :
    Dense {u : U | ∀ v ∈ U, Specialization.Specializes (g u) (g v) ∧ Specialization.Specializes (G u) (G v)} :=
  dense_graph_relations ho hc hg hG

namespace ProjectiveModel.StableOverAlgebraics

variable {X : Type} [TopologicalSpace X] {M : ProjectiveModel X n} (hM : M.StableOverAlgebraics)
    {Z : Subvariety X} {base : Vec k → X} {j : Fin n}

/-- The second tuple may include auxiliary graph coordinates in any
finite indexing set. The density assumption uses the topology of the
projective model, and the conclusion is dense in the parameter topology. -/
theorem dense_graph_points (ho : IsOpen U) (hc : IsPreconnected U)
    (hj : ∀ v ∈ U, M.rep (base v) j ≠ 0) (hg : AnalyticOnNhd ℂ (M.chart j ∘ base) U)
    (hG : AnalyticOnNhd ℂ G U) (hZ : closure (base '' U) = (Z : Set X)) :
    Dense {u : U | M.arithmeticClosure {base u} = (hM.envelope Z : Set X) ∧
      AlgebraicRelationsPersist (fun t => G (u.val + t))} := by
  refine (dense_graph_relations ho hc hg hG).mono ?_
  intro u hu
  have hx : base u ∈ (Z : Set X) := hZ ▸ subset_closure (mem_image_of_mem base u.property)
  have hy : (Z : Set X) ⊆ M.arithmeticClosure {base u} := by
    rw [← hZ]
    refine closure_minimal ?_ (M.arithmeticClosure_closed _)
    rintro _ ⟨v, hv, rfl⟩
    exact (M.mem_arithmeticClosure_iff_chart (hj u u.property) (hj v hv)).mpr (hu v hv).1
  refine ⟨Subset.antisymm (M.arithmeticClosure_mono (singleton_subset_iff.mpr hx))
    (M.arithmeticClosure_minimal (hM.arithmeticClosure_defined _) hy), ?_⟩
  intro p hp
  simp only [add_zero] at hp
  have ht : Tendsto (fun t : Vec k => u.val + t) (𝓝 0) (𝓝 u.val) := by
    simpa only [add_zero] using (continuous_const_add u.val).tendsto (0 : Vec k)
  filter_upwards [ht.eventually (ho.mem_nhds u.property)] with t ht'
  exact (hu _ ht').2 p hp

/-- Full source dimension at any one point of the piece gives
Zariski density, without assuming a parametrization of all of Z. -/
theorem dense_graph_points_of_immersion [IrreducibleSpace X]
    (hfin : Order.height (whole X) < ⊤) (ho : IsOpen U) (hc : IsPreconnected U)
    (hj : ∀ v ∈ U, M.rep (base v) j ≠ 0) (hg : AnalyticOnNhd ℂ (M.chart j ∘ base) U)
    (hG : AnalyticOnNhd ℂ G U) (hz : base '' U ⊆ (Z : Set X)) (hd : sdim Z ≤ (k : ℤ))
    {v : Vec k} (hv : v ∈ U) (hi : Function.Injective (fderiv ℂ (M.chart j ∘ base) v)) :
    Dense {u : U | M.arithmeticClosure {base u} = (hM.envelope Z : Set X) ∧
      AlgebraicRelationsPersist (fun t => G (u.val + t))} := by
  apply hM.dense_graph_points ho hc hj hg hG
  have hu : ∀ᶠ t in 𝓝 v, t ∈ U := ho.mem_nhds hv
  have hl : ∀ᶠ t in 𝓝 v, base t ∈ closure (base '' U) :=
    hu.mono fun _ h => subset_closure (mem_image_of_mem base h)
  obtain ⟨W, hW, hk⟩ := M.exists_subvariety_of_immersion hfin isClosed_closure hl
    (hu.mono hj) (hg v hv) hi
  have hsub := closure_minimal hz Z.isClosed
  have he : W = Z := by
    by_contra hn
    have hh := sdim_strictMono hfin (lt_of_le_of_ne (show W ≤ Z from hW.trans hsub) hn)
    exact hh.not_ge (hd.trans hk)
  exact Subset.antisymm hsub (he ▸ hW)

end ProjectiveModel.StableOverAlgebraics
end ZilberPink.Coordinates
