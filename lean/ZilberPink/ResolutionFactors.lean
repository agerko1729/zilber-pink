import ZilberPink.ResolutionDivide

/-!
# Analytic factors of a resolved germ
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

variable {d : ℕ} {f g : Vec d → ℂ}

theorem split_exp {a : Ex d} (ha : a ≠ 0) :
    ∃ (i : Fin d) (b : Ex d), a = Pi.single i 1 + b ∧ ∑ j, b j < ∑ j, a j := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  let b := update a i (a i - 1)
  have he : a = Pi.single i 1 + b := by
    funext j
    by_cases h : j = i
    · subst j; simp [b]; omega
    simp [b,h]
  refine ⟨i,b,he,?_⟩
  rw [he]
  simp [Pi.single_apply,Finset.sum_add_distrib]

theorem Normal.factors (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : Normal (fun x => f x * g x)) : Normal f ∧ Normal g := by
  obtain ⟨a,h⟩ := h
  suffices ∀ n, ∀ {f g : Vec d → ℂ} {a : Ex d}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
      Form a (fun x => f x * g x) → ∑ j, a j = n → Normal f ∧ Normal g from this _ hf hg h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f g a hf hg h hn
    obtain ⟨u,hu,h₀,he⟩ := h
    by_cases ha : a = 0
    · have hh := he.self_of_nhds
      rw [ha,mon_zero,one_mul] at hh
      have h' : f 0 * g 0 ≠ 0 := fun hn => h₀ (hh.symm.trans hn)
      exact ⟨Normal.unit hf (left_ne_zero_of_mul h'),Normal.unit hg (right_ne_zero_of_mul h')⟩
    obtain ⟨i,b,rfl,hb⟩ := split_exp ha
    simp only [mon_add,mon_single,mul_assoc] at he
    have hl {f g : Vec d → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
        (he : ∀ᶠ x in 𝓝 0, f x * g x = x i * (mon b x * u x))
        (hh : ∀ᶠ x in 𝓝 0, f (update x i 0) = 0) : Normal f ∧ Normal g := by
      obtain ⟨v,hv,he'⟩ := divide hf i hh
      have hh : Form b (fun x => v x * g x) := by
        refine ⟨u,hu,h₀,generic_eq (hv.fun_mul hg) ((analytic_mon b 0).fun_mul hu) ?_⟩
        filter_upwards [generic_le_nhds he,generic_le_nhds he',generic_all] with x he he' hx
        rw [he',mul_assoc] at he
        exact mul_left_cancel₀ (hx i) he
      obtain ⟨hv,hg⟩ := ih _ (hb.trans_eq hn) hv hg hh rfl
      exact ⟨((Normal.coordinate i).mul hv).congr (EventuallyEq.symm he'),hg⟩
    rcases divide_product hf hg i (he.mono fun _ h h' => by rw [h,h',zero_mul]) with h|h
    · exact hl hf hg he h
    exact (hl hg hf (he.mono fun _ h => (mul_comm _ _).trans h) h).symm

theorem Normal.of_prod {ι : Type} (F : Finset ι) {g : ι → Vec d → ℂ}
    (hg : ∀ i ∈ F, AnalyticAt ℂ (g i) 0) (h : Normal (fun x => ∏ i ∈ F, g i x)) {i : ι} (hi : i ∈ F) :
    Normal (g i) := by
  classical
  rw [← Finset.insert_erase hi] at h
  simp only [Finset.prod_insert (Finset.notMem_erase _ _)] at h
  exact (h.factors (hg i hi) (Finset.analyticAt_fun_prod _ fun j hj => hg j (Finset.mem_of_mem_erase hj))).1

end
end ZilberPink.ComplexGerms.Resolution
