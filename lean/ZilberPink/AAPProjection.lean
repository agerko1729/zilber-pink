import ZilberPink.AAPDimension

/-!
# Uniformly choosing coordinates for low polynomial relations

One selection of coordinates works for every low-height polynomial
sequence. For each sequence the relation holds on the whole prime
locus at almost every index of the ultrafilter.
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates Separation PrimeChart MvPolynomial
noncomputable section

variable {n k : ℕ}

private def addHead (j : Fin k ↪ Fin n) : Fin (k+1) ↪ Fin (n+1) where
  toFun := Fin.cons 0 (fun i => (j i).succ)
  inj' := Fin.cons_injective_of_injective (by rintro ⟨i,h⟩; exact Fin.succ_ne_zero _ h)
    ((Fin.succEmb n).injective.comp j.injective)

private theorem graph_select (j : Fin k ↪ Fin n) (p : JetRing n) (y : Vec n) :
    graphTuple p y ∘ addHead j = Fin.cons (eval y p) (y ∘ j) := by
  change graphTuple p y ∘ Fin.cons 0 (fun i => (j i).succ) = _
  ext i
  induction i using Fin.cases <;> simp [graphTuple]

private theorem dimension_empty : dimension (∅ : Finset (Fin n)) = n := by
  have he : free (∅ : Finset (Fin n)) = ⊤ := top_unique fun _ _ i hi => by simp at hi
  rw [dimension,he,finrank_top,Module.finrank_pi,Fintype.card_fin]

namespace MaximalSystem

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec n} (N : MaximalSystem L u z)

private theorem row_ne_zero (a : ℕ) (i : Fin n) : N.p a i ≠ 0 := by
  intro hi
  apply N.det a
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  change eval (z a) (pderiv j (N.p a i)) = 0
  rw [hi,map_zero,map_zero]

theorem exists_low_relation (hu : Tendsto u (L : Filter ℕ) atTop) (j : Fin (dimension N.s) ↪ Fin n)
    (q : ℕ → JetRing n) (hq : LowHeight L u q) :
    ∃ f : ℕ → JetRing (dimension N.s + 1), LowHeight L u f ∧
      ∀ᶠ a in (L : Filter ℕ), f a ≠ 0 ∧ ∀ y ∈ PrimeChart.locus (N.prime a),
        eval (Fin.cons (eval y (q a)) (y ∘ j)) (f a) = 0 := by
  classical
  let t := fun a => graphTuple (q a) (z a)
  let b := addHead j
  obtain ⟨G⟩ := exists_maximalSystem hu t
  obtain ⟨R⟩ := exists_maximalSystem hu (fun a => t a ∘ b)
  have hg := N.graph_dimension G hu hq
  have hr : dimension R.s ≤ dimension N.s := by
    obtain ⟨a,h,hg',hG,hR⟩ :=
      ((G.exact_tangent_projection b R hu).and (hg.and (G.system.zero.and R.system.zero))).exists
    calc
      dimension R.s = Module.finrank ℂ (zariskiTangent (R.prime a) (t a ∘ b)) :=
        ((R.chart a).finrank_zariskiTangent hR).symm
      _ ≤ Module.finrank ℂ (zariskiTangent (G.prime a) (t a)) := by
        rw [← h]
        exact Submodule.finrank_map_le _ _
      _ = dimension N.s := ((G.chart a).finrank_zariskiTangent hG).trans hg'.1
  have hs : R.s.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, dimension_empty] at hr
    omega
  obtain ⟨i,hi⟩ := hs
  refine ⟨fun a => R.p a i,R.system.low i,?_⟩
  filter_upwards [hg,R.system.zero,R.exact_projection_mem G b hu (.of_forall fun _ => rfl)]
    with a ha hR hm
  refine ⟨R.row_ne_zero a i,fun y hy => ?_⟩
  have hh := ha.2 y hy _ (hm _ ((R.chart a).row_mem hR hi))
  rw [eval_rename] at hh
  rw [← graph_select j (q a) y]
  exact hh

theorem exists_low_projection (hu : Tendsto u (L : Filter ℕ) atTop) :
    ∃ j : Fin (dimension N.s) ↪ Fin n,
      (∀ᶠ a in (L : Filter ℕ), (PrimeSpectrum.comap (rename j).toRingHom (N.prime a)).asIdeal = ⊥) ∧
      ∀ q : ℕ → JetRing n, LowHeight L u q → ∃ f : ℕ → JetRing (dimension N.s + 1), LowHeight L u f ∧
        ∀ᶠ a in (L : Filter ℕ), f a ≠ 0 ∧ ∀ y ∈ PrimeChart.locus (N.prime a),
          eval (Fin.cons (eval y (q a)) (y ∘ j)) (f a) = 0 := by
  have h : ∀ᶠ a in (L : Filter ℕ), ∃ j : Fin (dimension N.s) ↪ Fin n,
      (PrimeSpectrum.comap (rename j).toRingHom (N.prime a)).asIdeal = ⊥ :=
    .of_forall fun a => (N.chart a).exists_free_projection
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp h
  exact ⟨j,hj,N.exists_low_relation hu j⟩

end MaximalSystem
end
end ZilberPink.Precision.Locus
