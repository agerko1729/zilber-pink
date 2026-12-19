import ZilberPink.ArithmeticFrameFunctions

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover

variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G]

/-- A free group of deck transformations, transitive on each fiber. -/
structure Deck (M : Model P n) (G : Type) [Group G] where
  arrow : G → Arrow M M
  one : ∀ x, (arrow 1).map x = x
  mul : ∀ a b x, (arrow (a*b)).map x = (arrow a).map ((arrow b).map x)
  free : ∀ a x, (arrow a).map x = x → a = 1
  transitive : ∀ x y, M.π x = M.π y → ∃ g, (arrow g).map x = y

namespace Deck
variable (D : Deck M G)

abbrev act (a : G) := (D.arrow a).map
abbrev Word (G : Type) (n : ℕ) := G → Option (Fin (n+1))

def coord (M : Model P n) (x : M.Ω) : Option (Fin (n+1)) → ℂ
  | none => 1
  | some k => M.F.pos x k

def monomial (M : Model P n) [Fintype G] (u : Word G n) (x : M.Ω) : ℂ := ∏ g, coord M x (u g)

omit [Group G] in
theorem good [Fintype G] (h : M.IsArithmetic) (u : Word G n) : Good h (monomial M u) := by
  refine Good.prod _ fun g => ?_
  cases u g with
  | none => exact Good.one h
  | some k => exact Good.coord h k

private theorem separates (x : M.Ω) (g : G) :
    ∃ c : Option (Fin (n+1)) → ℂ, (∑ i, c i * coord M x i) = 1 ∧
      (g ≠ 1 → ∑ i, c i * coord M (D.act g x) i = 0) := by
  classical
  by_cases he : g = 1
  · exact ⟨fun i => if i = none then 1 else 0,by simp [coord],fun hn => (hn he).elim⟩
  have hv : M.F.pos x ≠ M.F.pos (D.act g x) := fun h => he (D.free g x (M.F.pos_inj h).symm)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  let a := M.F.pos x j
  let b := M.F.pos (D.act g x) j
  let c : Option (Fin (n+1)) → ℂ := fun i =>
    ((if i = some j then 1 else 0) - (if i = none then b else 0)) / (a-b)
  have hr (y : M.Ω) : ∑ i, c i * coord M y i = (M.F.pos y j - b) / (a-b) := by
    simp only [c,div_eq_mul_inv,sub_mul,Finset.sum_sub_distrib]
    simp [coord]
    exact mul_comm _ _
  refine ⟨c,?_,fun _ => ?_⟩
  · rw [hr]
    exact div_self (sub_ne_zero.mpr hj)
  · simp [hr,b]

/-- A finite family independent of x interpolates the point indicator
on its orbit. Only the coefficients of this pointwise interpolation vary. -/
theorem interpolate [Fintype G] [DecidableEq G] (x : M.Ω) :
    ∃ c : Word G n → ℂ, ∀ g, (∑ u, c u * monomial M u (D.act g x)) = if g = 1 then 1 else 0 := by
  classical
  choose c hc hk using D.separates x
  refine ⟨fun u => ∏ j, c j (u j),fun g => ?_⟩
  simp only [monomial,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j i => c j i * coord M (D.act g x) i)]
  split
  · rename_i he
    rw [he,show D.act 1 x = x from D.one x]
    simp [hc]
  · rename_i he
    exact Finset.prod_eq_zero (Finset.mem_univ g) (hk g he)

end Deck
end
end ZilberPink.ArithmeticFrame
