import ZilberPink.DirichletIterationBlend
import ZilberPink.DirichletWeightedCriterion

/-!
# Smooth selection from finitely many competing metrics
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Matrix Filter Set Hermitian Cut MeasureTheory
open scoped Topology ContDiff
noncomputable section

theorem switches {O : Set ℂ} (ho : IsOpen O) : ∃ f : ℕ → ℂ → ℝ,
    (∀ n, ContDiff ℝ ∞ (f n)) ∧ (∀ n t, f n t ∈ Icc 0 1) ∧
    (∀ n t, t ∉ O → f n t = 0) ∧ ∀ t ∈ O, ∀ᶠ n in atTop, f n t = 1 := by
  obtain ⟨p,hp,hc,h⟩ : ∃ p : ℂ → ℝ, support p = O ∧ ContDiff ℝ ∞ p ∧ range p ⊆ Icc 0 1 :=
    ho.exists_contDiff_support_eq
  let f := fun (n : ℕ) (x : ℂ) => Real.smoothTransition ((n:ℝ) * p x)
  refine ⟨f,fun _ => Real.smoothTransition.contDiff.comp (contDiff_const.mul hc),
    fun _ _ => ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,?_,?_⟩
  · intro n t ht
    have he : p t = 0 := not_ne_iff.mp (fun h' => ht (hp.subset h'))
    exact Real.smoothTransition.zero_of_nonpos (by rw [he,mul_zero])
  intro t ht
  have hpos : 0 < p t := lt_of_le_of_ne (h (mem_range_self t)).1 (show p t ≠ 0 from hp.symm.subset ht).symm
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / p t)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact Real.smoothTransition.one_of_one_le ((div_le_iff₀ hpos).mp (hN.le.trans (by exact_mod_cast hn)))

variable {α F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {K : Set ℂ}
    (P : α → Packet X ρ K) (O : α → Set ℂ) (k : α)

theorem select_packets (hc : IsCompact K) (hk : K ⊆ X.base) (ho : ∀ j, IsOpen (O j))
    (hA : ∀ j, AgreesOutside ((P j).metric 0) ((P k).metric 0) (interior K))
    {M : ℝ} (hM : ∀ j t, (P j).price Deformation.still t ≤ M) (I : Finset α) :
    ∃ Q : ℕ → Packet X ρ K,
      (∀ n, AgreesOutside ((Q n).metric 0) ((P k).metric 0) (interior K)) ∧
      (∃ C : ℝ, ∀ n t, (Q n).price Deformation.still t ≤ C) ∧
      (∀ n t, (∀ j ∈ I, t ∉ O j) → ((Q n).metric t).value = ((P k).metric t).value) ∧
      ∀ t, (∃ j ∈ I, t ∈ O j) → ∃ j ∈ I, t ∈ O j ∧
        ∀ᶠ n in atTop, ((Q n).metric t).value = ((P j).metric t).value := by
  classical
  induction I using Finset.induction with
  | empty =>
    exact ⟨fun _ => P k,fun _ => hA k,⟨M,fun _ => hM k⟩,fun _ _ _ => rfl,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨Q,hQ,⟨C,hC⟩,hout,hin⟩ := ih
    obtain ⟨f,hf,ha,hzero,hone⟩ := switches (ho i)
    have he (n : ℕ) : AgreesOutside ((P i).metric 0) ((Q n).metric 0) (interior K) :=
      fun p hp => (hA i p hp).trans (hQ n p hp).symm
    let R := fun n => (P i).interpolate (Q n) (hf n) (ha n) (he n)
    have hz (n : ℕ) (t : ℂ) (ht : t ∉ O i) : ((R n).metric t).value = ((Q n).metric t).value :=
      (P i).interpolate_zero (Q n) (hf n) (ha n) (he n) (hzero n t ht)
    refine ⟨R,?_,⟨2*(M+C),?_⟩,?_,?_⟩
    · intro n p hp
      exact ((P i).joint_fixed (Q n) (ha n) (he n) 0 p hp).trans (hQ n p hp)
    · intro n t
      have h := joint_total ((P i).metric t) ((Q n).metric t) (ha n t) hc hk
      rw [(R n).price_still hc hk t]
      rw [← (P i).price_still hc hk t,← (Q n).price_still hc hk t] at h
      exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (hM i t) (hC n t)) (by norm_num))
    · intro n t ht
      exact (hz n t (ht i (Finset.mem_insert_self ..))).trans (hout n t (fun j hj => ht j (Finset.mem_insert_of_mem hj)))
    intro t ht
    by_cases hh : t ∈ O i
    · exact ⟨i,Finset.mem_insert_self ..,hh,(hone t hh).mono fun n hn =>
        (P i).interpolate_one (Q n) (hf n) (ha n) (he n) hn⟩
    obtain ⟨j,hj,ht⟩ := ht
    have hj' : j ∈ I := (Finset.mem_insert.mp hj).resolve_left (fun e => hh (e ▸ ht))
    obtain ⟨a,ha',hx,he'⟩ := hin t ⟨j,hj',ht⟩
    exact ⟨a,Finset.mem_insert_of_mem ha',hx,he'.mono fun n hn => (hz n t hh).trans hn⟩

end
end ZilberPink.Energy.Dirichlet.Weighted
