import ZilberPink.GaugeDescentClasses

/-!
# Avoiding countably many proper conditions inside a single arithmetic orbit
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace GaugeDescent

open AffineTest MvPolynomial AffinePrincipal
variable {I J : Type} [Fintype I] [Countable J]

theorem avoid_coefficients (x : I → ℂ) (q : J → Poly I)
    (hq : ∀ j, ∃ σ : ArithmeticAut, eval (σ ∘ x) (q j) ≠ 0) :
    ∃ σ : ArithmeticAut, ∀ j, eval (σ ∘ x) (q j) ≠ 0 := by
  classical
  let e := Fintype.equivFin I
  let p : PrimeChart.Pol (Fintype.card I) := 1
  have hp : p ≠ 0 := one_ne_zero
  have ha : PrimeChart.ArithmeticProjection.Algebraic p := by
    intro t
    unfold p
    rw [coeff_one]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  let B := obj p hp
  let h := stable p ha hp
  let w : region p := ⟨x ∘ e.symm,by simp [region,p]⟩
  let a : B.X := into p w
  let v (z : B.X) := (back p z).val ∘ e
  have hv (q : Poly I) : IsClosed {z : B.X | eval (v z) q = 0} := by
    simpa only [eval_rename] using closed_zero p hp (rename e q)
  have he : v a = x := by
    unfold v a
    rw [back_into]
    exact funext fun i => congrArg x (e.symm_apply_apply i)

  have hb (σ : ArithmeticAut) : v (h.act σ a) = σ ∘ x := by
    rw [← he]
    have hh := (h.chart_act σ (nonzero p a)).2
    exact funext fun i => congrFun hh (e i).succ

  letI := B.M.t1
  letI := B.M.locallyCompactSpace_points
  let Y := h.envelope (ZilberPink.point a)
  have hy := h.envelope_defined (ZilberPink.point a)
  let D j := {z : B.X | eval (v z) (q j) = 0}
  let S := B.M.arithmeticExceptional (Y : Set B.X) ∪ range D
  have hs : S.Countable := (B.M.arithmeticExceptional_countable _).union (countable_range _)
  obtain ⟨y,hy',hn⟩ := B.M.exists_avoiding_countable Y hs (by
    rintro T (⟨ht,hu⟩|⟨j,rfl⟩)
    · exact ⟨B.M.isClosed_of_described ht,hu⟩
    obtain ⟨σ,hσ⟩ := hq j
    have hx : h.act σ a ∈ (Y : Set B.X) := by
      rw [← h.image_eq_of_definedOverAlgebraics hy σ]
      exact mem_image_of_mem _ (B.M.subset_arithmeticClosure _ (mem_singleton a))
    exact ⟨hv _,fun hh => hσ (hb σ ▸ (show eval (v (h.act σ a)) (q j) = 0 from hh hx))⟩)
  have hm : B.M.arithmeticClosure {a} = B.M.arithmeticClosure {y} := by
    rw [B.M.arithmeticClosure_singleton_eq hy' (fun ⟨u,hu,hv⟩ => hn ⟨u,.inl hu,hv⟩)]
    exact Subset.antisymm (B.M.subset_arithmeticClosure _) (B.M.arithmeticClosure_minimal hy Subset.rfl)
  obtain ⟨σ,rfl⟩ := h.exists_act_of_closure_eq hm
  exact ⟨σ,fun j ht => hn ⟨D j,.inr (mem_range_self j),by change MvPolynomial.eval (v (h.act σ a)) (q j) = 0;rwa [hb]⟩⟩

end GaugeDescent
end
end ZilberPink.Coordinates
