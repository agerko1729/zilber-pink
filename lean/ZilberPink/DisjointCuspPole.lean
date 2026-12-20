import ZilberPink.HeckeDegreeSheet
import ZilberPink.TriangleCuspRays

/-!
# Two independently varying Hecke sheets in a hypersurface

Take an integral ray on the product of sheets. Unless one of
the two levels is small, the pole orders of all support monomials
are distinct. Then no nonzero polynomial can vanish identically.
-/

namespace ZilberPink.Legendre.DisjointCusp

open CM CM.HeckeDegree Coordinates Filter MvPolynomial
open scoped Topology
noncomputable section

def four (v w : Vec 2) : Vec 4 := ![v 0,v 1,w 0,w 1]
abbrev Pol := MvPolynomial (Fin 4) ℂ
abbrev Index := Fin 4 →₀ ℕ

private def pairWeight (n x y : ℕ) := n*x+y

private theorem pairWeight_inj {n x y x' y' : ℕ} (hy : y < n) (hy' : y' < n)
    (he : pairWeight n x y = pairWeight n x' y') : x = x' ∧ y = y' := by
  have hn : 0 < n := by omega
  have h := congrArg (fun t => t / n) he
  simp only [pairWeight,Nat.mul_add_div hn,Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hy',add_zero] at h
  exact ⟨h,by simpa only [pairWeight,h,add_right_inj] using he⟩

private def weight (m n d : ℕ) (i : Index) :=
  pairWeight d (pairWeight m (i 0) (i 1)) (pairWeight n (i 2) (i 3))

open TriangleCusp (q)

private theorem limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun z => q z ^ k * Andre.j (k*z)) cusp (𝓝 1) := by
  simpa [TriangleCusp.ray,TriangleCusp.phase] using TriangleCusp.ray_limit hk 0

private theorem monomial_limit {m n d : ℕ} (hm : 0 < m) (hn : 0 < n) (hd : 0 < d) (i : Index) :
    Tendsto (fun z => q z ^ weight m n d i * ∏ j, four (sheet m (d*z)) (sheet n z) j ^ i j) cusp (𝓝 1) := by
  have h := ((((limit (Nat.mul_pos hm hd)).pow (i 0)).mul ((limit hd).pow (i 1))).mul
    ((limit hn).pow (i 2))).mul ((limit Nat.zero_lt_one).pow (i 3))
  simp only [one_pow,one_mul,Nat.cast_one,Nat.cast_mul,mul_assoc] at h
  refine h.congr' (.of_forall fun z => ?_)
  dsimp only
  rw [Fin.prod_univ_four]
  change _ = q z ^ weight m n d i * (Andre.j (m*(d*z))^i 0 * Andre.j (d*z)^i 1 * Andre.j (n*z)^i 2 * Andre.j z^i 3)
  have he : weight m n d i = (m*d)*i 0 + d*i 1 + n*i 2 + i 3 := by unfold weight pairWeight; ring
  rw [he]
  simp only [pow_add,pow_mul,mul_pow,pow_one]
  ring

theorem degree_of_product {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {P : Pol} (hp : P ≠ 0)
    (h : ∀ z w : ℂ, 0 < z.im → 0 < w.im → eval (four (sheet m z) (sheet n w)) P = 0) :
    m ≤ P.degreeOf 1 ∨ n ≤ P.degreeOf 3 := by
  classical
  by_contra! he
  let b := fun i : Index => pairWeight n (i 2) (i 3)
  let d := P.support.sup b + 1
  have hd : 0 < d := Nat.zero_lt_succ _
  let w := weight m n d
  let F := fun z : ℂ => four (sheet m (d*z)) (sheet n z)
  have hj : Set.InjOn w P.support := by
    intro i hi j hj heq
    obtain ⟨h₀,h₁⟩ := pairWeight_inj (Nat.lt_succ_of_le (Finset.le_sup (f:=b) hi))
      (Nat.lt_succ_of_le (Finset.le_sup (f:=b) hj)) heq
    have hv (t : Fin 4) : i t ≤ P.degreeOf t ∧ j t ≤ P.degreeOf t :=
      ⟨le_degreeOf_of_mem_support t hi,le_degreeOf_of_mem_support t hj⟩
    obtain ⟨ha,hb⟩ := pairWeight_inj ((hv 1).1.trans_lt he.1) ((hv 1).2.trans_lt he.1) h₀
    obtain ⟨hc,hd⟩ := pairWeight_inj ((hv 3).1.trans_lt he.2) ((hv 3).2.trans_lt he.2) h₁
    ext j
    fin_cases j <;> assumption
  obtain ⟨a,ha,hmax⟩ := P.support.exists_max_image w (support_nonempty.mpr hp)
  have ht (i : Index) (hi : i ∈ P.support) :
      Tendsto (fun z => q z ^ w a * ∏ j, F z j ^ i j) cusp (𝓝 (if i = a then 1 else 0)) := by
    by_cases he : i = a
    · rw [if_pos he,←he]
      exact monomial_limit hm hn hd i
    have hne := mt (hj hi ha) he
    have hh := hmax i hi
    have h' := (TriangleCusp.q_limit.pow (w a - w i)).mul (monomial_limit hm hn hd i)
    rw [if_neg he]
    rw [zero_pow (by omega : w a - w i ≠ 0),zero_mul] at h'
    simpa only [show weight m n d i = w i from rfl,←mul_assoc,←pow_add,Nat.sub_add_cancel hh] using h'
  let G := fun z => q z ^ w a * eval (F z) P
  have hh : Tendsto G cusp (𝓝 (P.coeff a)) := by
    have hu := tendsto_finsetSum P.support (fun i hi => (ht i hi).const_mul (P.coeff i))
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',if_pos ha] at hu
    refine hu.congr' (.of_forall fun z => ?_)
    unfold G
    rw [eval_eq',Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have he : G =ᶠ[cusp] fun _ => 0 := cusp_pos.mono fun z hz =>
    mul_eq_zero_of_right _ (h _ _ (d_pos hd hz) hz)
  exact mem_support_iff.mp ha (tendsto_nhds_unique hh (tendsto_const_nhds.congr' he.symm))

end
end ZilberPink.Legendre.DisjointCusp
