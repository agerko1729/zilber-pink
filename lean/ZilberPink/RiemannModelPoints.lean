import ZilberPink.RiemannModelPrime
import ZilberPink.RiemannModelNorm

/-!
# Equations for the joint values distinguish the points of every fiber
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Sheets
variable {Ω : Type} [TopologicalSpace Ω] {P : Finset ℂ} {π : Ω → punctured P}
    (S : Sheets π)

open Coordinates Characters.Equation
namespace CoordinatesOn
variable {S} {n : ℕ} (F : S.CoordinatesOn n)

open Polynomial
variable [ConnectedSpace Ω] [T2Space Ω]

abbrev affine := Principal.region F.spec (System.cut n P)

omit [T2Space Ω] in
theorem pos_mem (x : Ω) : F.pos x ∈ F.affine :=
  ⟨fun p hp => (F.in_ideal p).mp hp x,(System.cut_ne_zero _).mpr (π x).property⟩

def t (u : F.affine) : punctured P := ⟨u.val 0,(System.cut_ne_zero _).mp u.property.2⟩

/-- Every polynomial test has the value it takes at some actual point of the fiber. -/
theorem attained (u : F.affine) (p : PrimeChart.Pol (n+1)) :
    ∃ x, π x = F.t u ∧ MvPolynomial.eval (F.pos x) p = MvPolynomial.eval u.val p := by
  obtain ⟨q,hq⟩ := S.roots (Controlled.polynomial F.controlled_pos p)
  let r := q.eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) p
  have he (v : Vec (n+1)) :
      MvPolynomial.eval v r = q.eval₂ (evalRingHom (v 0)) (MvPolynomial.eval v p) := by
    have hc : (MvPolynomial.eval v).comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) =
        evalRingHom (v 0) := by ext <;> simp
    unfold r
    rw [hom_eval₂,hc]
  have hr : r ∈ F.ideal := (F.in_ideal r).mpr fun x => by
    rw [he]
    exact (hq (π x) _).mpr ⟨x,rfl,rfl⟩
  exact (hq (F.t u) _).mp ((he u.val).symm.trans (u.property.1 r hr))

/-- A product of coordinate differences excludes any spurious simultaneous tuple. -/
theorem realized (u : F.affine) : ∃ x, F.pos x = u.val := by
  classical
  by_contra! h
  let v := fun i => F.pos (S.list (F.t u) i)
  have hh (i : S.I) : ∃ j, v i j ≠ u.val j := by
    by_contra! hn
    exact h _ (funext hn)
  choose j hj using hh
  let r : PrimeChart.Pol (n+1) := ∏ i, (MvPolynomial.X (j i) - MvPolynomial.C (v i (j i)))
  have he (y : Vec (n+1)) : MvPolynomial.eval y r = ∏ i, (y (j i) - v i (j i)) := by simp [r]
  obtain ⟨x,hx,hq⟩ := F.attained u r
  obtain ⟨i,rfl⟩ := S.list_surj hx
  have hz : MvPolynomial.eval (v i) r = 0 := by
    rw [he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hn : MvPolynomial.eval u.val r ≠ 0 := by
    rw [he]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hj k).symm
  exact hn (hq.symm.trans hz)

end CoordinatesOn

end Sheets

end
end ZilberPink.RiemannCover
