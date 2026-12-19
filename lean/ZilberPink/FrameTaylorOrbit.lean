import ZilberPink.ArithmeticFramePolynomial
import ZilberPink.RiemannModelNorm

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open RiemannCover PathCover Polynomial
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {h : M.IsArithmetic} {f : M.Ω → ℂ}

private theorem reindex (h : M.IsArithmetic) (σ : ArithmeticAut) (t u : punctured P) (ht : σ t.val = u.val) :
    ∃ e : Equiv.Perm M.S.I, ∀ i, M.S.list u (e i) = (h.conjugate σ).map (M.S.list t i) := by
  have he (i) : M.π ((h.conjugate σ).map (M.S.list t i)) = u := by
    apply Subtype.ext
    rw [(h.conjugate σ).proj,M.S.list_proj]
    exact ht
  choose v hv using fun i => M.S.list_surj (he i)
  have hi : Injective v := by
    intro i j hij
    apply M.S.list_inj t
    apply (h.conjugate σ).equiv.injective
    change (h.conjugate σ).map _ = (h.conjugate σ).map _
    rw [← hv,← hv,hij]
  exact ⟨Equiv.ofBijective v ⟨hi,Finite.surjective_of_injective hi⟩,hv⟩

/-- The polynomial with roots the sheet values of an arithmetic
function has algebraic coefficients, even at collisions. -/
theorem Good.fiber_polynomial [Nonempty M.Ω] (hf : Good h f) :
    ∃ p : Polynomial Ring, ∀ t : punctured P, p.map (eval₂RingHom inc t.val) =
      ∏ i, (X-C (f (M.S.list t i))) := by
  obtain ⟨q,hq⟩ := M.S.equation hf.controlled
  have hg (σ : ArithmeticAut) (t u : punctured P) (ht : σ t.val = u.val) :
      q.map (evalRingHom u.val) = (q.map (evalRingHom t.val)).map σ.toRingHom := by
    obtain ⟨e,he⟩ := reindex h σ t u ht
    rw [hq,hq,Polynomial.map_prod,← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [he,hf.action,Polynomial.map_sub,map_X,map_C]
    rfl
  have ha (i k) : IsAlgebraic ℚ ((q.coeff i).coeff k) := by
    let hp := algebraic_punctures h
    apply Fuchsian.algebraic_coefficients_of_equivariant hp
    intro σ t ht
    have he := congrArg (fun v : Polynomial ℂ => v.coeff i)
      (hg σ ⟨t,ht⟩ ⟨σ t,Fuchsian.off_arithmetic hp σ ht⟩ rfl)
    simp only [coeff_map] at he
    exact he
  have he (i) : ∃ r : Ring, r.map inc = q.coeff i :=
    (Polynomial.mem_lifts _ (f := inc)).mp ((Polynomial.lifts_iff_coeff_lifts _).mpr
      (fun k => ⟨⟨_,mem_algebraicClosure_iff.mpr (ha i k)⟩,rfl⟩))
  obtain ⟨p,hp⟩ := (Polynomial.mem_lifts q (f := Polynomial.mapRingHom inc)).mp
    ((Polynomial.lifts_iff_coeff_lifts q).mpr he)
  refine ⟨p,fun t => ?_⟩
  rw [← hq,← hp,Polynomial.map_map]
  have hh : (evalRingHom t.val).comp (Polynomial.mapRingHom inc) = eval₂RingHom inc t.val := by
    ext <;> simp
  rw [hh]

end
end ZilberPink.ArithmeticFrame
