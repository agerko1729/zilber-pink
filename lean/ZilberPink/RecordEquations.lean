import ZilberPink.RecordPolynomial

/-!
# Equations for an arbitrary complex closed subset of a principal open
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

variable {p : Pol d} {hp : p ≠ 0} {A : Set (obj p hp).X}

theorem finite_equations (hA : IsClosed A) :
    ∃ F : Finset (Pol d), ∀ x, x ∈ A ↔ ∀ q ∈ F, eval (back p x).val q = 0 := by
  classical
  let M := model p
  obtain ⟨K,hK,rfl⟩ := (M.closed_iff A).mp hA
  obtain ⟨E,hE⟩ := hK.1
  have hf : (Ideal.span E).FG := IsNoetherian.noetherian _
  obtain ⟨F,hFE,hF⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp hf
  let dehom := fun q : Pol (d+1) => (MvPolynomial.finSuccEquiv ℂ d q).eval 1
  have he (q : Pol (d+1)) (x : part p) : eval (back p x).val (dehom q) = eval (M.chart 0 x) q := by
    let Q := MvPolynomial.finSuccEquiv ℂ d q
    have hv (v : Vec d) : eval v (Q.eval 1) = eval (Fin.cons 1 v) q := by
      rw [← (MvPolynomial.finSuccEquiv ℂ d).symm_apply_apply q,PrimeChart.eval_cons]
      change eval v (Q.eval 1) = Q.eval₂ (eval v) 1
      simp
    rw [hv,← chart_into,into_back]
  refine ⟨F.image dehom,fun x => ?_⟩
  change M.rep x ∈ K ↔ _
  rw [M.cone_chart (nonzero p x) hK,hE]
  constructor
  · rintro h _ hq
    obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp hq
    exact (he q x).trans (h q (hFE hq'))
  intro h
  have hker : E ⊆ RingHom.ker (MvPolynomial.eval (M.chart 0 x)) := by
    rw [← Submodule.span_le,hF,Submodule.span_le]
    exact fun q hq => (he q x).symm.trans (h _ (Finset.mem_image_of_mem _ hq))
  exact hker

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
