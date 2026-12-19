import ZilberPink.InertiaBranch
import ZilberPink.RiemannModelNorm
import ZilberPink.RiemannModelDiscriminant

/-!
# Reading a continuous branch from one separating coordinate
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

open PathCover

variable {P : Finset ℂ} {n : ℕ} (M : Model P n) {b : Place} {f : M.Ω → ℂ}

theorem coordinate_equation (hf : M.S.Controlled f) :
    ∃ p : Equation, (∀ t : punctured P, ∀ w, Equation.atPair p t.val w = 0 ↔
      ∃ x, M.π x = t ∧ f x = w) ∧ ∀ x, Injective (f ∘ M.S.list (M.π x)) →
      Equation.atPair p.derivative (M.π x).val (f x) ≠ 0 := by
  obtain ⟨p,hp⟩ := M.S.equation hf
  refine ⟨p,?_,?_⟩
  · intro t w
    rw [Equation.atPair,← eval_map,hp]
    simp only [eval_prod,eval_sub,eval_X,eval_C,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,sub_eq_zero]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨_,M.S.list_proj t i,hi.symm⟩
    rintro ⟨x,hx,hw⟩
    obtain ⟨i,rfl⟩ := M.S.list_surj hx
    exact ⟨i,hw.symm⟩
  intro x hx
  obtain ⟨i,hi⟩ := M.S.list_surj (show M.π x = M.π x from rfl)
  rw [Equation.atPair,← eval_map,← derivative_map,hp,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hi,derivative_mul]
  simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,
    derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr ?_
  exact fun he => (Finset.mem_erase.mp hj).1 (hx (he.symm.trans (congrArg f hi.symm)))

theorem eventually_separates (hf : M.S.Controlled f) {s : punctured P}
    (hs : Injective (f ∘ M.S.list s)) (b : Place) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ z : punctured P, z.val = b.input t → Injective (f ∘ M.S.list z) := by
  have hh := (M.S.bad_finite hf s hs).image Subtype.val
  exact (b.avoids hh).mono fun t ht z hz => by_contra fun hn => ht ⟨z,hn,hz⟩

theorem branch_of_scalar (hf : Continuous f) {g : ℂ → ℂ}
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ContinuousAt g t ∧
      ∃ x, (M.π x).val = b.input t ∧ f x = g t ∧ Injective (f ∘ M.S.list (M.π x))) :
    HasBranch M b := by
  classical
  obtain ⟨t,_,x,_⟩ := h.exists
  letI : Nonempty M.Ω := ⟨x⟩
  let F (t : ℂ) := Classical.epsilon (fun y : M.Ω =>
    (M.π y).val = b.input t ∧ f y = g t ∧ Injective (f ∘ M.S.list (M.π y)))
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (M.π (F t)).val = b.input t ∧ f (F t) = g t ∧
      Injective (f ∘ M.S.list (M.π (F t))) := h.mono fun _ ht => Classical.epsilon_spec ht.2
  refine ⟨F,?_⟩
  filter_upwards [h,nearby he,self_mem_nhdsWithin] with t ht he hn
  let s := M.π (F t)
  obtain ⟨i,hi⟩ := M.S.list_surj (show M.π (F t) = s from rfl)
  obtain ⟨hs,hv,hin⟩ := he.self_of_nhds
  have hb := (b.analytic_input hn).continuousAt
  have hpair (j : M.S.I) : ContinuousAt (M.S.branch s j ∘ b.input) t :=
    (M.S.A.chart _).cont.continuousAt.comp hb
  have hj (j : M.S.I) : ∀ᶠ w in 𝓝 t, f (M.S.branch s j (b.input w)) = g w → j = i := by
    by_cases hh : j = i
    · exact .of_forall fun _ _ => hh
    have hd : f (M.S.branch s j (b.input t)) ≠ g t := by
      rw [← hs,M.S.branch_center,← hv,← hi]
      exact hin.ne hh
    exact (((hf.continuousAt.comp (hpair j)).sub ht.1).eventually_ne (sub_ne_zero.mpr hd)).mono
      fun _ hu hv => (hu (sub_eq_zero.mpr hv)).elim
  refine ⟨(hpair i).congr_of_eventuallyEq ?_,hs⟩
  have hh : Tendsto b.input (𝓝 t) (𝓝 s.val) := hs ▸ hb.tendsto
  filter_upwards [he,hh.eventually (M.S.branch_eq_list s),eventually_all.mpr hj] with w hw hlist hidx
  obtain ⟨e,he⟩ := hlist (M.π (F w)) hw.1
  obtain ⟨k,hk⟩ := M.S.list_surj (show M.π (F w) = M.π (F w) from rfl)
  obtain ⟨j,rfl⟩ := e.surjective k
  have hval := (he j).trans hk
  rw [hidx j ((congrArg f hval).trans hw.2.1)] at hval
  exact hval.symm

end
end ZilberPink.RiemannCover.Inertia
