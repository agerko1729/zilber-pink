import ZilberPink.PointZilberPink

/-!
# A single polynomial containing every point with a strict dimension drop
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable {d : ℕ} (p : Pol d)

variable (hp : p ≠ 0)

theorem closed_zero (q : Pol d) :
    IsClosed {x : (obj p hp).X | MvPolynomial.eval (back p x).val q = 0} := by
  have h := (model p).isClosed_chart_equation 0 (MvPolynomial.rename Fin.succ q)
  simp only [nonzero,ne_eq,not_false_eq_true,true_implies,MvPolynomial.eval_rename] at h
  exact h

theorem exists_eval_ne {q : Pol d} (hq : q ≠ 0) :
    ∃ x : (obj p hp).X, MvPolynomial.eval (back p x).val q ≠ 0 := by
  obtain ⟨y,hy⟩ := nonempty_part (p*q) (mul_ne_zero hp hq)
  let t := back (p*q) ⟨y,hy⟩
  have h : MvPolynomial.eval t.val (p*q) ≠ 0 := t.property
  rw [map_mul,mul_ne_zero_iff] at h
  exact ⟨into p ⟨t.val,h.1⟩,by rw [back_into]; exact h.2⟩

theorem exists_separator {S : Set (obj p hp).X} (hS : IsClosed S) (hn : S ≠ univ) :
    ∃ q : Pol d, q ≠ 0 ∧ ∀ x ∈ S, MvPolynomial.eval (back p x).val q = 0 := by
  letI := (E d).irreducible_openPart (open_part p) (nonempty_part p hp)
  let M := model p
  let Y := whole (part p)
  have hj : ∃ x ∈ (Y : Set (part p)), M.rep x 0 ≠ 0 :=
    ⟨Classical.arbitrary _,mem_univ _,nonzero p _⟩
  obtain ⟨q,hq,he⟩ := M.exists_chart_separator hj hS (fun h => hn (univ_subset_iff.mp h))
  let Q := MvPolynomial.finSuccEquiv ℂ d q
  have hv (v : Vec d) : MvPolynomial.eval v (Q.eval 1) = MvPolynomial.eval (Fin.cons 1 v) q := by
    rw [← (MvPolynomial.finSuccEquiv ℂ d).symm_apply_apply q,PrimeChart.eval_cons]
    change MvPolynomial.eval v (Q.eval 1) = Q.eval₂ (MvPolynomial.eval v) 1
    simp
  have ht (x : part p) : MvPolynomial.eval (back p x).val (Q.eval 1) = MvPolynomial.eval (M.chart 0 x) q := by
    rw [hv,← chart_into,into_back]
  refine ⟨Q.eval 1,fun hh => hq ((M.mem_chartPrime _ Y hj _).mpr ?_),fun x hx =>
    (ht x).trans (he x hx (nonzero p x))⟩
  intro x _ _
  rw [← ht,hh,map_zero]

theorem pointBound_iff_polynomial {r : ℕ} (V : Variation (obj p hp).M r) :
    V.OpenPointBound ↔ ∃ q : Pol d, q ≠ 0 ∧ ∀ x, V.pointOrbitRank x + d < V.data.a (whole (obj p hp).X) →
      MvPolynomial.eval (back p x).val q = 0 := by
  have hd := dimension p hp
  constructor
  · rintro ⟨O,ho,⟨x,hx⟩,hb⟩
    obtain ⟨q,hq,he⟩ := exists_separator p hp ho.isClosed_compl (fun h => h.ge (mem_univ x) hx)
    refine ⟨q,hq,fun y hy => he y fun hz => ?_⟩
    have ht := hb y hz
    omega
  rintro ⟨q,hq,he⟩
  refine ⟨_,(closed_zero p hp q).isOpen_compl,exists_eval_ne p hp hq,fun x hx => ?_⟩
  by_contra! h
  exact hx (he x (by omega))

end AffinePrincipal
end
end ZilberPink.Coordinates
