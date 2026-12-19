import ZilberPink.ResolutionFactors

/-!
# Comparing coordinate monomials through their difference
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

variable {d : ℕ} {a b : Ex d} {f g : Vec d → ℂ}

theorem Form.near_ne (hf : Form a f) : ∀ᶠ x in 𝓝 0, f x ≠ 0 ↔ ∀ i, a i ≠ 0 → x i ≠ 0 := by
  obtain ⟨u,hu,h₀,he⟩ := hf
  filter_upwards [he,hu.continuousAt.eventually_ne h₀] with x hx h
  rw [hx,mul_ne_zero_iff,and_iff_left h,mon_ne_iff]

theorem Form.origin (hf : Form a f) (ha : a ≠ 0) : f 0 = 0 := by
  obtain ⟨u,_,_,he⟩ := hf
  rw [he.self_of_nhds,mon_origin a ha,zero_mul]

private theorem distinct_face (hf : Form a f) (hg : Form b g) (hb : b ≠ 0)
    (h : ∀ i, a i = 0 ∨ b i = 0) {j : Fin d} (hj : a j = 0) :
    ¬ (∀ᶠ x in 𝓝 0, x j = 0 → f x = g x) := by
  intro he
  let t := fun (x : Vec d) (i : Fin d) => if a i = 0 then 0 else x i
  have ht : Continuous t := by
    refine continuous_pi fun i => ?_
    by_cases ha : a i = 0 <;> simp only [t,ha,if_true,if_false] <;> fun_prop
  have h₀ : t 0 = 0 := funext fun i => by simp [t]
  have hz := ht.tendsto 0
  rw [h₀] at hz
  obtain ⟨x,hx,he,hf,hg⟩ := (generic_all.and
    (generic_le_nhds (hz.eventually (he.and (hf.near_ne.and hg.near_ne))))).exists
  have hu : f (t x) ≠ 0 := hf.mpr fun i hi => by simpa [t,hi] using hx i
  have hv : g (t x) ≠ 0 := (he (by simp [t,hj])) ▸ hu
  apply hb
  funext i
  by_contra hi
  exact hg.mp hv i hi (by simp [t,(h i).resolve_right hi])

private theorem comparable_disjoint (hf : Form a f) (hg : Form b g) (h : ∀ i, a i = 0 ∨ b i = 0)
    (he : Simple (fun x => f x - g x)) : a = 0 ∨ b = 0 := by
  by_contra! hn
  have hh (j : Fin d) : ¬ (∀ᶠ x in 𝓝 0, x j = 0 → f x = g x) := by
    rcases h j with hj|hj
    · exact distinct_face hf hg hn.2 h hj
    exact fun hz => distinct_face hg hf hn.1 (fun i => (h i).symm) hj
      (hz.mono fun _ hk he => (hk he).symm)
  rcases he with he|⟨c,hc⟩
  · obtain ⟨j,_,_⟩ := split_exp hn.1
    exact hh j (he.mono fun _ hv _ => sub_eq_zero.mp hv)
  have he₀ : f 0 - g 0 = 0 := by rw [hf.origin hn.1,hg.origin hn.2,sub_self]
  have hc' : c ≠ 0 := by
    intro hz
    exact (hc.near_ne.self_of_nhds.mpr (by simp [hz])) he₀
  obtain ⟨j,b',hj,_⟩ := split_exp hc'
  apply hh j
  filter_upwards [hc.near_ne] with x hx hz
  by_contra heq
  exact hx.mp (sub_ne_zero.mpr heq) j (by simp [hj]) hz

private theorem simple_cancel {c : Ex d} {h : Vec d → ℂ} (hh : AnalyticAt ℂ h 0)
    (hs : Simple (fun x => mon c x * h x)) : Simple h := by
  rcases hs with he|hn
  · left
    apply generic_eq hh analyticAt_const
    filter_upwards [generic_le_nhds he,generic_mon_ne c] with x hx hc
    exact (mul_eq_zero.mp hx).resolve_left hc
  exact .inr (hn.factors (analytic_mon c 0) hh).2

theorem Simple.congr (hf : Simple f) (he : f =ᶠ[𝓝 0] g) : Simple g := by
  rcases hf with hf|hf
  · exact .inl (he.symm.trans hf)
  exact .inr (hf.congr he)

theorem Form.comparable (hf : Form a f) (hg : Form b g)
    (hs : Simple (fun x => f x - g x)) : a ≤ b ∨ b ≤ a := by
  let c := fun i => min (a i) (b i)
  have ha : a = c + (a - c) := funext fun i => by simp only [Pi.add_apply,Pi.sub_apply,c]; omega
  have hb : b = c + (b - c) := funext fun i => by simp only [Pi.add_apply,Pi.sub_apply,c]; omega
  obtain ⟨u,hu,h₀,he⟩ := hf
  obtain ⟨v,hv,h₁,he'⟩ := hg
  let F := fun x => mon (a-c) x * u x
  let G := fun x => mon (b-c) x * v x
  have hF : Form (a-c) F := ⟨u,hu,h₀,Eventually.of_forall fun _ => rfl⟩
  have hG : Form (b-c) G := ⟨v,hv,h₁,Eventually.of_forall fun _ => rfl⟩
  have ht : Simple (fun x => F x - G x) := by
    apply simple_cancel (c := c) (hF.analytic.fun_sub hG.analytic)
    apply hs.congr
    filter_upwards [he,he'] with x hx hx'
    rw [hx,hx',ha,hb,mon_add,mon_add]
    unfold F G
    ring
  have hi (i) : (a-c) i = 0 ∨ (b-c) i = 0 := by simp only [Pi.sub_apply,c]; omega
  rcases comparable_disjoint hF hG hi ht with h|h
  · left; rw [ha,h,add_zero]; exact fun _ => min_le_right _ _
  right; rw [hb,h,add_zero]; exact fun _ => min_le_left _ _

end
end ZilberPink.ComplexGerms.Resolution
