import ZilberPink.BKUTorusNorm
import ZilberPink.BKUTorusInterpolation

/-!
# The split torus in the closure of rational points

At the interpolating parameter all factors except the original
split operator equal the identity. At integer parameters off
the denominator locus the product is rational.
-/

namespace ZilberPink.Coordinates.RankZeroTorus

open Set MvPolynomial
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}

def rationalCentral (w : ℤ) (a : Fin r → ℤ) (B : Mat r) : Set (Mat r) :=
  {T ∈ pointGroup w a B | Commute (grade w a B) T ∧ ∃ e : RationalChange r, e.l = T}

private theorem list_single {κ : Type} (f : κ → Mat r) (k : κ)
    (h : ∀ i, i ≠ k → f i = 1) (l : List κ) (hm : k ∈ l) (hd : l.Nodup) :
    (l.map f).prod = f k := by
  induction l with
  | nil => simp at hm
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons]
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hd
    by_cases he : i = k
    · subst i
      have hh : (l.map f).prod = 1 := by
        apply List.prod_eq_one
        intro X hX
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hX
        exact h j fun eq => hi (eq ▸ hj)
      rw [hh,mul_one]
    rw [h i he,one_mul,ih ((List.mem_cons.mp hm).resolve_left (Ne.symm he)) hl]

variable {Q : Matrix (Fin r) (Fin r) ℚ} (hB : Polarized w a Q B)
    (h₀ : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) = 0)

include hB h₀ in
theorem split_mem_closure {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    splitOperator w a B u v ∈ frameClosure (rationalCentral w a B) := by
  classical
  let I := Index w a B
  letI : Fintype I := (finite_orbit (hB.algebraic_grade_of_rank_zero h₀)).fintype
  let k : I := origin w a B
  let z : Bool → ℂ := fun b => if b then u else v
  obtain ⟨ι,p,x,hk,ho,hg⟩ := interpolate (fun i : I => i.val) Subtype.val_injective k z
  let D := ∏ i : I, p true i * p false i
  have hd (y) : eval y D ≠ 0 ↔ ∀ i, eval y (p true i) ≠ 0 ∧ eval y (p false i) ≠ 0 := by
    simp [D,Finset.prod_ne_zero_iff]
  have hx : eval x D ≠ 0 := by
    apply (hd x).mpr
    intro i
    by_cases h : i = k
    · subst i
      rw [hk,hk]
      exact ⟨hu,hv⟩
    rw [ho _ _ h,ho _ _ h]
    exact ⟨one_ne_zero,one_ne_zero⟩
  let f (i : I) (y : ι → ℂ) := i.factor (eval y (p true i)) (eval y (p false i))
  let L : List I := Finset.univ.toList
  let F := fun y => (L.map (fun i => f i y)).prod
  have he : F x = splitOperator w a B u v := by
    have hh (i) (hi : i ≠ k) : f i x = 1 := by
      unfold f
      rw [ho _ _ hi,ho _ _ hi,i.factor_one hB.basis]
    have hl := list_single (fun i => f i x) k hh L (by simp [L]) (Finset.nodup_toList _)
    change F x = f k x at hl
    rw [hl]
    unfold f
    rw [hk,hk]
    exact origin_factor hB.basis u v
  have hr (i j) : Fraction D (fun y => F y i j) := by
    refine Fraction.list_product L (f:=f) ?_ i j
    intro t _ m n
    exact Fraction.split w a t.frame _ _ (fun y hy => ((hd y).mp hy t).1)
      (fun y hy => ((hd y).mp hy t).2) m n
  have hm (y : ι → ℂ) (hy : ∀ t, ∃ n : ℤ, (n:ℂ) = y t) (hn : eval y D ≠ 0) :
      F y ∈ rationalCentral w a B := by
    exact norm_rational hB h₀ (fun i => eval y (p true i)) (fun i => eval y (p false i))
      ((hd y).mp hn) (fun σ i => hg y hy σ true i _ rfl) (fun σ i => hg y hy σ false i _ rfl)
  refine ⟨splitOperator_det_ne w a B hB.basis hu hv,fun q hq => ?_⟩
  rw [←he]
  have h := Fraction.polynomial (f:=fun y (ij : Fin r × Fin r) => F y ij.1 ij.2)
    (fun ij => hr ij.1 ij.2) q
  exact h.zero_of_grid (fun y hy hn => hq _ (hm y hy hn)) x hx

end
end ZilberPink.Coordinates.RankZeroTorus
