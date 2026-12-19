import ZilberPink.ACYLines

/-!
# Algebraicity of horizontal maps on principal opens

The connected open set is the complement of the zero set
of one complex polynomial. Test logarithmic extensions on
lines through just one point. The directions tested need
only form a nonmeagre set.
-/

namespace ZilberPink.Fuchsian

open Set Coordinates PrimeChart
open scoped Matrix.Norms.Frobenius

variable {d r : ℕ}

def HorizontalOn (p : Pol d) (A B : Vec d → Vec d → Mat r) (F : Vec d → Mat r) : Prop :=
  ∀ x, MvPolynomial.eval x p ≠ 0 → AnalyticAt ℂ F x ∧
    ∀ v, fderiv ℂ F x v = B x v * F x - F x * A x v

def LogarithmicLines (p : Pol d) (A : Vec d → Vec d → Mat r) (a : Vec d) (S : Set (Vec d)) : Prop :=
  ∀ v ∈ S, LogarithmicEnds (punctures p a v) (fun z => A (line a v z) v)

def RegularOn (p : Pol d) (F : Vec d → Mat r) : Prop :=
  ∃ (N : ℕ) (q : Matrix (Fin r) (Fin r) (Pol d)), ∀ x, MvPolynomial.eval x p ≠ 0 →
    ∀ i j, F x i j = MvPolynomial.eval x (q i j) / MvPolynomial.eval x p ^ N

variable {a : Vec d} {p : Pol d} {S : Set (Vec d)} {F : Vec d → Mat r} {A B : Vec d → Vec d → Mat r}

theorem HorizontalOn.line (h : HorizontalOn p A B F) (hp : MvPolynomial.eval a p ≠ 0) (v : Vec d) :
    Horizontal (punctures p a v) (fun z => A (line a v z) v) (fun z => B (line a v z) v)
      (F ∘ line a v) := by
  intro z hz
  obtain ⟨ha,he⟩ := h _ ((off_punctures hp v z).mp hz)
  have hl : HasDerivAt (Fuchsian.line a v) v z := by
    simpa only [one_smul,id_eq,Fuchsian.line] using ((hasDerivAt_id z).smul_const v).const_add a
  exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt z hl).congr_deriv (he v)

theorem regularOn_of_line_tests (hp : MvPolynomial.eval a p ≠ 0) (hs : ¬ IsMeagre S)
    (ha : ∀ x, MvPolynomial.eval x p ≠ 0 → AnalyticAt ℂ F x)
    (hl : ∀ v ∈ S, Regular (punctures p a v) (F ∘ line a v)) : RegularOn p F := by
  classical
  let L (i : Fin r × Fin r) : Mat r →ₗ[ℂ] ℂ :=
    { toFun := fun X => X i.1 i.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h (i : Fin r × Fin r) : ∃ (N : ℕ) (q : Pol d), ∀ x, MvPolynomial.eval x p ≠ 0 →
      F x i.1 i.2 = MvPolynomial.eval x q / MvPolynomial.eval x p ^ N := by
    refine rational_on_principal_open (f := fun x => F x i.1 i.2) hp
      (fun x hx => ((L i).toContinuousLinearMap.analyticAt _).comp (ha x hx)) hs fun v hv => ?_
    obtain ⟨N,q,hq⟩ := hl v hv
    exact ⟨N,line_denominator (f := fun x => F x i.1 i.2) (q := q i.1 i.2) hp (fun z hz => hq z hz i.1 i.2)⟩
  choose n q hq using h
  let N := Finset.univ.sup n
  refine ⟨N,fun i j => q (i,j) * p^(N - n (i,j)),fun x hx i j => ?_⟩
  have htt := (eq_div_iff (pow_ne_zero _ hx)).mp (hq (i,j) x hx)
  have hn : n (i,j) ≤ N := Finset.le_sup (Finset.mem_univ _)
  apply (eq_div_iff (pow_ne_zero _ hx)).mpr
  rw [map_mul,map_pow,← htt,mul_assoc,← pow_add,Nat.add_sub_of_le hn]

theorem HorizontalOn.regular (h : HorizontalOn p A B F) (hp : MvPolynomial.eval a p ≠ 0) (hs : ¬ IsMeagre S)
    (ha : LogarithmicLines p A a S) (hb : LogarithmicLines p B a S) : RegularOn p F :=
  regularOn_of_line_tests hp hs (fun x hx => (h x hx).1)
    (fun v hv => (h.line hp v).regular_of_logarithmicEnds (ha v hv) (hb v hv))

end ZilberPink.Fuchsian
