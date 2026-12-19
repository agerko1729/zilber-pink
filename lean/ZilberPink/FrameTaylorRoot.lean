import ZilberPink.FrameTaylorOrbit
import ZilberPink.FrameTaylorEquation

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open PathCover RiemannCover Polynomial FrameTaylor
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {h : M.IsArithmetic} {f : M.Ω → ℂ}

/-- Separation is only required from the selected value on one fiber. -/
def Separates (M : Model P n) (f : M.Ω → ℂ) (x : M.Ω) : Prop :=
  ∀ y, M.π y = M.π x → y ≠ x → f y ≠ f x

theorem Good.equation (hf : Good h f) {x : M.Ω} (hx : Separates M f x) :
    ∃ p : Biv, (∀ y, place (M.π y).val (f y) p = 0) ∧
      place (M.π x).val (f x) p.derivative ≠ 0 := by
  haveI : Nonempty M.Ω := ⟨x⟩
  obtain ⟨p,hp⟩ := hf.fiber_polynomial
  refine ⟨p,fun y => ?_,?_⟩
  · change p.eval₂ _ _ = 0
    rw [← eval_map,hp,eval_prod]
    obtain ⟨i,hi⟩ := M.S.list_surj (rfl : M.π y = M.π y)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  obtain ⟨i,hi⟩ := M.S.list_surj (rfl : M.π x = M.π x)
  let q := ∏ j ∈ Finset.univ.erase i, (X-C (f (M.S.list (M.π x) j)))
  have he : p.map (eval₂RingHom inc (M.π x).val) = q * (X-C (f x)) := by
    rw [hp,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),hi]
  have hn : q.eval (f x) ≠ 0 := by
    simp only [q,eval_prod,eval_sub,eval_X,eval_C]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have ht : M.S.list (M.π x) j ≠ x := fun hy =>
      (Finset.mem_erase.mp hj).1 (M.S.list_inj _ (hy.trans hi.symm))
    exact sub_ne_zero.mpr (hx _ (M.S.list_proj _ j) ht).symm
  change p.derivative.eval₂ _ _ ≠ 0
  rw [← eval_map,← derivative_map,he,derivative_mul]
  simpa using hn

private theorem indicator (h : M.IsArithmetic) (x : M.Ω) (ha : IsAlgebraic ℚ (M.π x).val) :
    ∃ f, Good h f ∧ f x ≠ 0 ∧ (∀ y, M.π y = M.π x → y ≠ x → f y = 0) := by
  classical
  let I := ↥((M.S.fiber (M.π x)).erase x)
  have hu (i : I) : ∃ k, M.F.pos x k ≠ M.F.pos i.val k := by
    by_contra! he
    exact (Finset.mem_erase.mp i.property).1 (M.F.pos_inj (funext he)).symm
  choose k hk using hu
  have he (i : I) : M.π i.val = M.π x := (M.S.mem_fiber _ _).mp (Finset.mem_erase.mp i.property).2
  let c (i : I) : K := ⟨_,mem_algebraicClosure_iff.mpr (h.layer ha ⟨i.val,he i⟩ (k i))⟩
  refine ⟨fun y => ∏ i : I, (M.F.pos y (k i) - inc (c i)),?_,?_,fun y hy hn => ?_⟩
  · refine Good.prod _ fun i => ?_
    simpa [sub_eq_add_neg] using (Good.coord h (k i)).add (Good.const h (-c i))
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hk i)
  let i : I := ⟨y,Finset.mem_erase.mpr ⟨hn,(M.S.mem_fiber _ _).mpr hy⟩⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

/-- Adding a multiple of an indicator removes collisions with the
chosen value, so every function is a difference of two separated ones. -/
theorem perturb (h : M.IsArithmetic) (f : M.Ω → ℂ) (x : M.Ω) (ha : IsAlgebraic ℚ (M.π x).val) :
    ∃ g, Good h g ∧ Separates M g x ∧ Separates M (fun y => f y + g y) x := by
  obtain ⟨u,hu,hn,hz⟩ := indicator h x ha
  let T := range (fun y : M.layer (M.π x) => (f y.val - f x) / u x)
  have ht : T.Finite := finite_range _
  obtain ⟨m,hm⟩ := (ht.preimage (f := fun m : ℕ => (m:ℂ)) Nat.cast_injective.injOn).exists_notMem
  have hm' : (m:ℂ) ≠ 0 := fun he => hm ⟨⟨x,rfl⟩,by simp [he]⟩
  refine ⟨fun y => (m:ℂ)*u y,?_,fun y hy he => ?_,fun y hy he hh => ?_⟩
  · simpa using (Good.const h (m:K)).mul hu
  · change (m:ℂ) * u y ≠ m * u x
    rw [hz y hy he,mul_zero]
    exact Ne.symm (mul_ne_zero hm' hn)
  refine hm ⟨⟨y,hy⟩,(div_eq_iff hn).mpr ?_⟩
  change f y + m*u y = f x + m*u x at hh
  rw [hz y hy he,mul_zero,add_zero] at hh
  exact sub_eq_iff_eq_add'.mpr hh

end
end ZilberPink.ArithmeticFrame
