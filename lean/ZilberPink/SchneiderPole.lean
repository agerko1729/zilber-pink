import ZilberPink.SchneiderCurve

/-!
# Regular algebraic centers, including for complex multiplication

The scaled Weierstrass coordinates need algebraic cubic
coefficients. There is no condition on the period ratio.
-/

namespace ZilberPink.Schneider.ExpPeriod

open Function Filter Set Polynomial
open scoped Topology
noncomputable section

variable (L : PeriodPair)

def pole (a z : ℂ) := ((z-a)^2*L.weierstrassPExcept a z + 1 - (z-a)^2/a^2)

theorem pole_analytic (a : ℂ) : AnalyticAt ℂ (pole L a) a := by
  have ht : AnalyticAt ℂ (fun z => (z-a)^2) a := (analyticAt_id.sub analyticAt_const).pow 2
  exact (((ht.mul (L.analyticAt_weierstrassPExcept a)).add analyticAt_const).sub
    (ht.mul analyticAt_const))

theorem pole_self (a : ℂ) : pole L a a = 1 := by simp [pole]

theorem pole_eq {a z : ℂ} (ha : a ∈ L.lattice) (hz : z ≠ a) :
    pole L a z = (z-a)^2*L.weierstrassP z := by
  unfold pole
  rw [← L.ite_eq_one_sub_sq_mul_weierstrassP a ha,if_neg hz]

theorem surjective (c : ℂ) : ∃ z ∉ L.lattice, L.weierstrassP z = c := by
  classical
  by_contra! h
  let f := fun z => if z ∈ L.lattice then 0 else (L.weierstrassP z-c)⁻¹
  have ha (a : ℂ) : AnalyticAt ℂ f a := by
    by_cases ha : a ∈ L.lattice
    · let g := fun z : ℂ => (z-a)^2
      have hg : AnalyticAt ℂ g a := (analyticAt_id.sub analyticAt_const).pow 2
      have he : (pole L a a - g a*c) ≠ 0 := by simp [pole_self,g]
      have hh : AnalyticAt ℂ (fun z => g z/(pole L a z - g z*c)) a :=
        hg.div ((pole_analytic L a).sub (hg.mul analyticAt_const)) he
      refine hh.congr ?_
      filter_upwards [L.compl_lattice_diff_singleton_mem_nhds a] with z hz
      by_cases he : z = a
      · simp [f,g,he,ha]
      have ht : z ∉ L.lattice := fun h => hz ⟨h,he⟩
      simp only [f,if_neg ht,g,pole_eq L ha he,← mul_sub]
      field_simp [sub_ne_zero.mpr he,sub_ne_zero.mpr (h z ht)]
    have he : AnalyticAt ℂ (fun z => (L.weierstrassP z-c)⁻¹) a :=
      ((L.analyticOnNhd_weierstrassP _ ha).sub analyticAt_const).inv (sub_ne_zero.mpr (h a ha))
    refine he.congr ?_
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds ha] with z hz
    exact (if_neg hz).symm
  have hd : Differentiable ℂ f := fun z => (ha z).differentiableAt
  have hb : IsCompact (range f) := IsZLattice.isCompact_range_of_periodic L.lattice f hd.continuous (by
    intro z w hw
    have ht : z+w ∈ L.lattice ↔ z ∈ L.lattice := by
      constructor
      · intro hz; simpa using L.lattice.sub_mem hz hw
      exact fun hz => L.lattice.add_mem hz hw
    have he : L.weierstrassP (z+w) = L.weierstrassP z := L.weierstrassP_add_coe z ⟨w,hw⟩
    simp only [f,ht,he])
  obtain ⟨t,ht⟩ := hd.exists_const_forall_eq_of_bounded hb.isBounded
  have h₀ := (ht (L.ω₁/2)).trans (ht 0).symm
  have hg := L.ω₁_div_two_notMem_lattice
  simp [f,hg,sub_ne_zero.mpr (h _ hg)] at h₀

theorem center {w : ℂ} (hw : w ≠ 0) (hg : IsAlgebraic ℚ (L.g₂*w^4))
    (hh : IsAlgebraic ℚ (L.g₃*w^6)) :
    ∃ u ∉ L.lattice, L.derivWeierstrassP u ≠ 0 ∧
      IsAlgebraic ℚ (w^2*L.weierstrassP u) ∧ IsAlgebraic ℚ (w^3*L.derivWeierstrassP u) := by
  let G := L.g₂*w^4
  let H := L.g₃*w^6
  let p := C 4*X^3-C G*X-C H
  have hn : p ≠ 0 := ne_zero_of_natDegree_gt (show 0 < p.natDegree by
    have hd : p.natDegree = 3 := by unfold p;compute_degree!
    omega)
  obtain ⟨_,⟨n,rfl⟩,hx⟩ := (infinite_range_of_injective (Nat.cast_injective (R:=ℂ))).exists_notMem_finite
    (finite_setOf_isRoot hn)
  obtain ⟨u,hu,he⟩ := surjective L ((n:ℂ)/w^2)
  have hv : w^2*L.weierstrassP u = n := by rw [he,mul_div_cancel₀ _ (pow_ne_zero _ hw)]
  have hy : (w^3*L.derivWeierstrassP u)^2 = p.eval (n:ℂ) := by
    rw [mul_pow,L.derivWeierstrassP_sq _ hu,←hv]
    simp only [p,eval_sub,eval_mul,eval_C,eval_X,eval_pow,G,H]
    ring
  have hs (i : ℕ) : IsIntegral ℚ (i:ℂ) := (integralClosure ℚ ℂ).natCast_mem _
  refine ⟨u,hu,fun h => hx (by rw [h,mul_zero,zero_pow (by decide)] at hy;exact hy.symm),
    hv.symm ▸ (hs n).isAlgebraic,?_⟩
  apply IsIntegral.isAlgebraic
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [hy]
  simp only [p,eval_sub,eval_mul,eval_C,eval_X,eval_pow]
  exact (((hs 4).mul ((hs n).pow 3)).sub (hg.isIntegral.mul (hs n))).sub hh.isIntegral

end
end ZilberPink.Schneider.ExpPeriod

namespace ZilberPink.Schneider

/-- The meromorphic coordinate needs only a period pair and a scaling. -/
structure Scaled where
  L : PeriodPair
  w : ℂ

def Curve.scaled (D : Curve) : Scaled := ⟨D.L, D.w⟩

namespace Scaled

noncomputable section

variable (D : Scaled)

def xFn (z : ℂ) := D.w^2*D.L.weierstrassP z
def line (u β z : ℂ) := D.xFn (u+β*z)

theorem x_analytic {z : ℂ} (h : z ∉ D.L.lattice) : AnalyticAt ℂ D.xFn z :=
  analyticAt_const.mul (D.L.analyticOnNhd_weierstrassP z h)

theorem x_add (z : ℂ) {a : ℂ} (ha : a ∈ D.L.lattice) : D.xFn (z+a) = D.xFn z :=
  congrArg (D.w^2 * ·) (D.L.weierstrassP_add_coe z ⟨a,ha⟩)

def pole (a z : ℂ) := D.w^2*ExpPeriod.pole D.L a z

theorem pole_analytic (a : ℂ) : AnalyticAt ℂ (D.pole a) a :=
  analyticAt_const.mul (ExpPeriod.pole_analytic D.L a)

theorem pole_self (a : ℂ) : D.pole a a = D.w^2 := by rw [pole,ExpPeriod.pole_self,mul_one]

theorem pole_eq {a z : ℂ} (ha : a ∈ D.L.lattice) (hz : z ≠ a) :
    D.pole a z = (z-a)^2*D.xFn z := by
  rw [pole,ExpPeriod.pole_eq D.L ha hz,xFn]
  ring
end
end Scaled
end ZilberPink.Schneider

namespace ZilberPink.Schneider.Curve

noncomputable section

variable (D : Curve)

def pole (a z : ℂ) := D.w^2*ExpPeriod.pole D.L a z

theorem pole_analytic (a : ℂ) : AnalyticAt ℂ (D.pole a) a := D.scaled.pole_analytic a

theorem pole_self (a : ℂ) : D.pole a a = D.w^2 := D.scaled.pole_self a

theorem pole_eq {a z : ℂ} (ha : a ∈ D.L.lattice) (hz : z ≠ a) :
    D.pole a z = (z-a)^2*D.xFn z := D.scaled.pole_eq ha hz

theorem surjective (c : ℂ) : ∃ z ∉ D.L.lattice, D.xFn z = c := by
  obtain ⟨z,hz,he⟩ := ExpPeriod.surjective D.L (c/D.w^2)
  exact ⟨z,hz,by rw [xFn,he,mul_div_cancel₀ _ (pow_ne_zero _ D.hw)]⟩

structure Center where
  z : ℂ
  regular : z ∉ D.L.lattice
  hy : D.yFn z ≠ 0
  hx_alg : IsAlgebraic ℚ (D.xFn z)
  hy_alg : IsAlgebraic ℚ (D.yFn z)

theorem exists_center : Nonempty D.Center := by
  obtain ⟨z,hz,hs,hx,hy⟩ := ExpPeriod.center D.L D.hw D.algebraic₂ D.algebraic₃
  exact ⟨⟨z,hz,mul_ne_zero (pow_ne_zero _ D.hw) hs,hx,hy⟩⟩

end
end ZilberPink.Schneider.Curve
