import ZilberPink.SchneiderCurve

/-!
# Removing poles of the elliptic coordinate and obtaining a regular algebraic center
-/

namespace ZilberPink.Schneider

open Function Filter Set
open scoped Topology
noncomputable section

namespace Curve

variable (D : Curve)

def pole (a z : ℂ) := D.w^2*((z-a)^2*D.L.weierstrassPExcept a z + 1 - (z-a)^2/a^2)

theorem pole_analytic (a : ℂ) : AnalyticAt ℂ (D.pole a) a := by
  have ht : AnalyticAt ℂ (fun z => (z-a)^2) a := (analyticAt_id.sub analyticAt_const).pow 2
  exact analyticAt_const.mul (((ht.mul (D.L.analyticAt_weierstrassPExcept a)).add analyticAt_const).sub
    (ht.mul analyticAt_const))

theorem pole_self (a : ℂ) : D.pole a a = D.w^2 := by simp [pole]

theorem pole_eq {a z : ℂ} (ha : a ∈ D.L.lattice) (hz : z ≠ a) :
    D.pole a z = (z-a)^2*D.xFn z := by
  unfold pole xFn
  rw [← D.L.ite_eq_one_sub_sq_mul_weierstrassP a ha,if_neg hz]
  ring

theorem surjective (c : ℂ) : ∃ z ∉ D.L.lattice, D.xFn z = c := by
  classical
  by_contra! h
  let f := fun z => if z ∈ D.L.lattice then 0 else (D.xFn z-c)⁻¹
  have ha (a : ℂ) : AnalyticAt ℂ f a := by
    by_cases ha : a ∈ D.L.lattice
    · let g := fun z : ℂ => (z-a)^2
      have hg : AnalyticAt ℂ g a := (analyticAt_id.sub analyticAt_const).pow 2
      have he : (D.pole a a - g a*c) ≠ 0 := by simp [pole_self,g,D.hw]
      have hh : AnalyticAt ℂ (fun z => g z/(D.pole a z - g z*c)) a :=
        hg.div ((D.pole_analytic a).sub (hg.mul analyticAt_const)) he
      refine hh.congr ?_
      filter_upwards [D.L.compl_lattice_diff_singleton_mem_nhds a] with z hz
      by_cases he : z = a
      · simp [f,g,he,ha]
      have ht : z ∉ D.L.lattice := fun h => hz ⟨h,he⟩
      simp only [f,if_neg ht,g,D.pole_eq ha he,← mul_sub]
      field_simp [sub_ne_zero.mpr he,sub_ne_zero.mpr (h z ht)]
    have he : AnalyticAt ℂ (fun z => (D.xFn z-c)⁻¹) a :=
      ((D.x_analytic ha).sub analyticAt_const).inv (sub_ne_zero.mpr (h a ha))
    refine he.congr ?_
    filter_upwards [D.L.isClosed_lattice.isOpen_compl.mem_nhds ha] with z hz
    exact (if_neg hz).symm
  have hd : Differentiable ℂ f := fun z => (ha z).differentiableAt
  have hb : IsCompact (range f) := IsZLattice.isCompact_range_of_periodic D.L.lattice f hd.continuous (by
    intro z w hw
    have ht : z+w ∈ D.L.lattice ↔ z ∈ D.L.lattice := by
      constructor
      · intro hz; simpa using D.L.lattice.sub_mem hz hw
      exact fun hz => D.L.lattice.add_mem hz hw
    simp only [f,ht,D.x_add _ hw])
  obtain ⟨t,ht⟩ := hd.exists_const_forall_eq_of_bounded hb.isBounded
  have h₀ := (ht (D.L.ω₁/2)).trans (ht 0).symm
  have hg := D.L.ω₁_div_two_notMem_lattice
  simp [f,hg,sub_ne_zero.mpr (h _ hg)] at h₀

structure Center where
  z : ℂ
  regular : z ∉ D.L.lattice
  hy : D.yFn z ≠ 0
  hx_alg : IsAlgebraic ℚ (D.xFn z)
  hy_alg : IsAlgebraic ℚ (D.yFn z)

theorem exists_center : Nonempty D.Center := by
  have he : ∃ n : ℕ, D.cubic.eval (n:ℂ) ≠ 0 := by
    by_contra! h
    apply D.cubic_ne
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact (infinite_range_of_injective (Nat.cast_injective (R:=ℂ))).mono (by rintro _ ⟨n,rfl⟩; exact h n)
  obtain ⟨n,hn⟩ := he
  obtain ⟨a,ha,hx⟩ := D.surjective n
  have ht := D.cubic_eval ha
  rw [hx] at ht
  have hy : D.yFn a ≠ 0 := by intro h; simp [h] at ht; exact hn ht.symm
  have hs (i : ℕ) : IsIntegral ℚ (i:ℂ) := (integralClosure ℚ ℂ).natCast_mem _
  have h₁ : IsAlgebraic ℚ (D.xFn a) := hx.symm ▸ (hs n).isAlgebraic
  have h₂ : IsIntegral ℚ (D.yFn a) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [ht]
    simp only [cubic,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
    exact (((hs 4).mul ((hs n).pow 3)).sub (D.algebraic₂.isIntegral.mul (hs n))).sub D.algebraic₃.isIntegral
  exact ⟨⟨a,ha,hy,h₁,h₂.isAlgebraic⟩⟩

end Curve
end
end ZilberPink.Schneider
