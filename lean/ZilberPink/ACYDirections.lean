import ZilberPink.ACYTaylor
import ZilberPink.AABGeneric

/-!
# Clearing one denominator on a principal open

A polynomial germ on each of a nonmeagre set of lines
suffices. The exponent of the denominator and the degree
of the numerator may vary with the line.
-/

namespace ZilberPink.Fuchsian

open Filter Set Coordinates PrimeChart MvPolynomial
open scoped Topology

variable {d : ℕ} {a : Vec d} {S : Set (Vec d)}

private theorem analytic_eval (p : Pol d) (x : Vec d) : AnalyticAt ℂ (fun x => eval x p) x :=
  AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p

private theorem polynomial_of_nonmeagre (hs : ¬ IsMeagre S) (p : Pol d)
    (h : ∀ x ∈ S, eval x p = 0) (x : Vec d) : eval x p = 0 := by
  let g := fun y => eval y p
  have hg : AnalyticOnNhd ℂ g univ := fun y _ => analytic_eval p y
  have hc : IsClosed {y | g y = 0} := isClosed_eq (continuousOn_univ.mp hg.continuousOn) continuous_const
  have hi : (interior {y | g y = 0}).Nonempty := by
    by_contra hn
    have hm : IsNowhereDense {y | g y = 0} := by
      rw [IsNowhereDense,hc.closure_eq,not_nonempty_iff_eq_empty.mp hn]
    exact hs (hm.isMeagre.mono h)
  obtain ⟨y,hy⟩ := hi
  exact hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ y)
    (mem_interior_iff_mem_nhds.mp hy) (mem_univ x)

/-- One member of a countable family is a polynomial germ if one
member is polynomial along each of a nonmeagre set of directions. -/
theorem polynomial_germ_of_lines {I : Type} [Countable I] {f : I → Vec d → ℂ}
    (ha : ∀ i, AnalyticAt ℂ (f i) a) (hs : ¬ IsMeagre S)
    (h : ∀ v ∈ S, ∃ (i : I) (q : Polynomial ℂ), (f i ∘ line a v) =ᶠ[𝓝 0] fun z => q.eval z) :
    ∃ (i : I) (q : Pol d), f i =ᶠ[𝓝 a] fun x => eval x q := by
  choose T hT using ha
  let H := fun j : I × ℕ => {v : Vec d | ∀ k, j.2 < k → T j.1 k (fun _ => v) = 0}
  have hh : S ⊆ ⋃ j, H j := by
    intro v hv
    obtain ⟨i,q,hq⟩ := h v hv
    exact mem_iUnion.mpr ⟨(i,q.natDegree),fun _ hk => line_taylor_eq_zero (hT i) hq hk⟩
  obtain ⟨⟨i,N⟩,hi⟩ : ∃ j, ¬ IsMeagre (H j) := by
    by_contra! hn
    exact hs ((isMeagre_iUnion hn).mono hh)
  refine ⟨i,polynomial_germ_of_taylor (hT i) (N := N) fun k hk v => ?_⟩
  obtain ⟨p,hp⟩ := taylor_polynomial k (T i k) 0
  simp only [sub_zero] at hp
  rw [hp]
  exact polynomial_of_nonmeagre hi p (fun y hy => (hp y).symm.trans (hy k hk)) v

theorem rational_on_principal_open {p : Pol d} {f : Vec d → ℂ} (hp : eval a p ≠ 0)
    (ha : ∀ x, eval x p ≠ 0 → AnalyticAt ℂ f x) (hs : ¬ IsMeagre S)
    (hl : ∀ v ∈ S, ∃ (N : ℕ) (q : Polynomial ℂ),
      (fun z => f (line a v z) * eval (line a v z) p ^ N) =ᶠ[𝓝 0] fun z => q.eval z) :
    ∃ (N : ℕ) (q : Pol d), ∀ x, eval x p ≠ 0 → f x = eval x q / eval x p ^ N := by
  let F := fun (n : ℕ) (x : Vec d) => f x * eval x p ^ n
  have hf (n) : AnalyticOnNhd ℂ (F n) {x | eval x p ≠ 0} :=
    fun x hx => (ha x hx).mul ((analytic_eval p x).pow n)
  obtain ⟨N,q,hq⟩ := polynomial_germ_of_lines (fun n => hf n a hp) hs hl
  have he := (hf N).eqOn_of_preconnected_of_eventuallyEq (fun x _ => analytic_eval q x)
    (PathCover.pathConnected_polynomial hp).isConnected.isPreconnected hp hq
  exact ⟨N,q,fun x hx => (eq_div_iff (pow_ne_zero _ hx)).mpr (he hx)⟩

end ZilberPink.Fuchsian
