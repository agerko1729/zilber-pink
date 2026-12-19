import ZilberPink.CoverReturnEquation

/-!
# Cofinite finiteness of the projected low locus

The size of the exceptional set need not
be bounded uniformly in the index.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Metric Coordinates Separation
open scoped Topology
noncomputable section

open LineApprox.LocalPacket.Cluster

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {N : MaximalSystem L u x}
    {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}

open CycloSpecialization (atValue)
open LineApprox.LocalPacket (view)

private theorem eventually_nonzero {E : CoeffField} {G : Polynomial (Polynomial E)} (h : G ≠ 0) :
    ∀ᶠ t in cofinite, atValue G t ≠ 0 := by
  have hn : view G.leadingCoeff ≠ 0 := fun hh => Polynomial.leadingCoeff_ne_zero.mpr h
    ((Polynomial.map_eq_zero_iff (algebraMap E ℂ).injective).mp hh)
  filter_upwards [(Polynomial.finite_setOf_isRoot hn).compl_mem_cofinite] with t ht
  intro he
  apply ht
  have hh : (atValue G t).coeff G.natDegree = 0 := by rw [he,Polynomial.coeff_zero]
  simpa [atValue,Polynomial.coeff_map,view,Polynomial.eval_map,Polynomial.IsRoot] using hh

variable {κ g : ℝ}

theorem cofinite_line_fibers (N : MaximalSystem L u x) {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ)
    (hl : dimension N.s = 1) (i : Fin (dimension N.s)) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ z in cofinite, {y ∈ PrimeChart.locus (N.prime a) | y (j i) = z}.Finite := by
  choose p hp he using N.fine_relation hu hm hj hκ
  obtain ⟨b,_,h⟩ := exists_common_budget (p := fun a i => p i a) hu.2 hp
  filter_upwards [h,eventually_all.mpr he] with a h he
  obtain ⟨K,fK,D,_,hd,hd',hp⟩ := h
  letI := fK
  have hg (k : Fin n) : ∃ G : Polynomial (Polynomial K), G ≠ 0 ∧
      ∀ z, atValue G z = specializeHead (p k a) (fun _ => z) := by
    obtain ⟨q,hq,_⟩ := (hp k).2.exists_preimage hd hd'
    obtain ⟨G,hG⟩ := line_equation q
    rw [← hq] at hG
    refine ⟨G,fun h => ?_,hG⟩
    have h₀ : ‖x a (j i) - x a (j i)‖ < fineRadius u κ a := by
      rw [sub_self,norm_zero]
      exact Real.exp_pos _
    apply (he k).1 _ (FineSheet.line_mem hl i h₀)
    rw [← hG,h,atValue,Polynomial.map_zero]
  choose G hG he' using hg
  filter_upwards [eventually_all.mpr (fun k => eventually_nonzero (hG k))] with z hz
  refine (Curve.candidates G z).finite_toSet.subset ?_
  rintro y ⟨hy,ht⟩
  have hy' : y ∘ j = fun _ => z := by
    funext k
    have : k = i := Fin.ext (by have := k.isLt; have := i.isLt; omega)
    rwa [this]
  apply Curve.mem_candidates hz
  intro k
  rw [he',← hy']
  exact (he k).2 _ hy

end
end ZilberPink.Precision.Locus.MaximalSystem
