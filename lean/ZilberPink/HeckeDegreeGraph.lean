import ZilberPink.CMHeightScalar
import ZilberPink.AAEDominance

/-!
# Exact projection of fixed scalar graphs
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Precision MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n m : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u k : ℕ → ℕ} {Z : ℕ → Subvariety X} {x : ℕ → X} {j : Fin n}

local notation "K" => algebraicClosure ℚ ℂ
local notation "ι" => algebraMap K ℂ

theorem ScalarEquations.finite_graph {f : X → ℂ} (hf : M.ScalarEquations f ι) (j : Fin n) :
    ∃ S : Finset (MvPolynomial (Fin (n+1)) ℂ), (∀ p ∈ S, ∀ e, IsAlgebraic ℚ (p.coeff e)) ∧
      ∀ x, M.rep x j ≠ 0 → ∀ z, z = f x ↔ ∀ p ∈ S, eval (Fin.cons z (M.chart j x)) p = 0 := by
  classical
  obtain ⟨E,hE⟩ := hf j
  let F := fun q => MvPolynomial.map ι ((finSuccEquiv K n).symm q)
  obtain ⟨T,hT,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (F '' E)).mp
    (IsNoetherian.noetherian (Ideal.span (F '' E)))
  refine ⟨T,?_,?_⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := hT hp
    exact Chow.algebraic_map _
  intro x hx z
  let v : Vec (n+1) := Fin.cons z (M.chart j x)
  have hv q : eval v (F q) = q.eval₂ (eval₂Hom ι (M.chart j x)) z := by
    unfold F
    rw [eval_map]
    change Specialization.value (Fin.cons z (M.chart j x)) ((finSuccEquiv K n).symm q) = _
    rw [Specialization.value_cons,AlgEquiv.apply_symm_apply]
    rfl
  rw [hE x hx z]
  constructor
  · intro h p hp
    obtain ⟨q,hq,rfl⟩ := hT hp
    exact (hv q).trans (h q hq)
  intro h q hq
  have hl : Ideal.span (F '' E) ≤ RingHom.ker (eval v) := he.le.trans (Submodule.span_le.mpr h)
  exact (hv q).symm.trans (hl (Ideal.subset_span ⟨q,hq,rfl⟩))

theorem ScalarEquations.low_graph {f : X → ℂ} (hf : M.ScalarEquations f ι)
    (hu : Tendsto u (L : Filter ℕ) atTop) {z : ℕ → Vec m} (G : Locus.MaximalSystem L u z)
    (i : Fin (n+1) ↪ Fin m)
    (he : ∀ᶠ a in (L : Filter ℕ), M.rep (x a) j ≠ 0 ∧ z a ∘ i = Fin.cons (f (x a)) (M.chart j (x a))) :
    ∀ᶠ a in (L : Filter ℕ), ∀ t ∈ PrimeChart.locus (G.prime a), ∀ y,
      M.rep y j ≠ 0 → Fin.tail (t ∘ i) = M.chart j y → t (i 0) = f y := by
  obtain ⟨E,hE,hm⟩ := hf.finite_graph j
  have hw (p) (hp : p ∈ E) : ∀ᶠ a in (L : Filter ℕ), rename i p ∈ (G.prime a).asIdeal := by
    apply (G.low_iff hu ((lowHeight_const hu (hE p hp)).rename i)).mpr
    filter_upwards [he] with a ha
    simpa only [eval_rename,ha.2] using (hm _ ha.1 _).mp rfl p hp
  filter_upwards [(eventually_all_finset E).mpr hw] with a ha t ht y hj hy
  apply (hm y hj _).mpr
  intro p hp
  rw [← hy,show Fin.cons (t (i 0)) (Fin.tail (t ∘ i)) = t ∘ i from Fin.cons_self_tail (t ∘ i)]
  exact (eval_rename _ _ _).symm.trans (ht _ (ha p hp))

end
end ZilberPink.Coordinates.ProjectiveModel
