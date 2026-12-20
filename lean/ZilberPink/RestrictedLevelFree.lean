import ZilberPink.RestrictedLevelNeat
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! Neat subgroups contain no nonidentity elements of finite order. -/

namespace ZilberPink.Coordinates

variable {r : ℕ} {Γ : Subgroup (RationalChange r)}

theorem NeatLevel.eq_one (h : NeatLevel Γ) {e : RationalChange r}
    (he : e ∈ Γ) (hf : IsOfFinOrder e) : e = 1 := by
  obtain ⟨k,hk,hh⟩ := hf.exists_pow_eq_one
  have hp : e.l ^ k = 1 := by rw [← RationalChange.pow_l,hh,RationalChange.one_l]
  apply RationalChange.eq_of_left_eq
  rw [RationalChange.one_l]
  let A := e.l.mulVecLin
  let T := A - LinearMap.id
  suffices hT : T = 0 by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [Matrix.one_mulVec]
    exact sub_eq_zero.mp (LinearMap.congr_fun hT v)
  by_contra hT
  let U := T.range
  have hn : U ≠ ⊥ := fun ht => hT (LinearMap.range_eq_bot.mp ht)
  letI := Submodule.nontrivial_iff_ne_bot.mpr hn
  have ha : ∀ x ∈ U, A x ∈ U := by
    rintro _ ⟨x,rfl⟩
    refine ⟨A x,?_⟩
    change A (A x) - A x = A (A x - x)
    rw [map_sub]
  let F : Module.End ℂ U := A.restrict ha
  obtain ⟨c,hc⟩ := F.exists_eigenvalue
  obtain ⟨x,hx⟩ := hc.exists_hasEigenvector
  have heq : e.l.mulVec x.val = c • x.val := congrArg Subtype.val hx.apply_eq_smul
  have hne : x.val ≠ 0 := fun hz => hx.2 (Subtype.ext hz)
  have hv (n : ℕ) : (e.l ^ n).mulVec x.val = c^n • x.val := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,heq,smul_smul,pow_succ]
  have hpow : c^k = 1 := by
    apply smul_left_injective ℂ hne
    change c^k • x.val = (1 : ℂ) • x.val
    rw [← hv,hp,Matrix.one_mulVec,one_smul]
  have hc' : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hk.ne'] at hpow
    exact zero_ne_one hpow
  let z := Units.mk0 c hc'
  have hz : z ∈ e.eigenvalueGroup := Subgroup.subset_closure ⟨x.val,hne,heq⟩
  have ho : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,Units.ext hpow⟩
  have hc₁ : c = 1 := congrArg Units.val (h e he z hz ho)
  rw [hc₁,one_smul] at heq
  obtain ⟨y,hy⟩ := x.property
  have hy' : e.l.mulVec y = y + x.val := by
    change e.l.mulVec y - y = x.val at hy
    exact sub_eq_iff_eq_add'.mp hy
  have hy'' (n : ℕ) : (e.l ^ n).mulVec y = y + (n : ℂ) • x.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',← Matrix.mulVec_mulVec,ih,Matrix.mulVec_add,Matrix.mulVec_smul,hy',heq,
        Nat.cast_succ,add_smul,one_smul]
      abel
  have ht := hy'' k
  rw [hp,Matrix.one_mulVec] at ht
  exact smul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') hne (add_eq_left.mp ht.symm)

end ZilberPink.Coordinates
