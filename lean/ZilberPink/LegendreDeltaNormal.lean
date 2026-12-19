import ZilberPink.LegendreDeltaCusp

/-!
# Removing the zero and pole of the Legendre discriminant quotient
-/

namespace ZilberPink.Legendre.Delta

open Function Set Filter
open scoped Topology
noncomputable section

structure Expansion where
  m : ℕ
  pos : 0 < m
  a : ℂ → ℂ
  analytic : AnalyticAt ℂ a 0
  ne : a 0 ≠ 0
  eqn : ∀ᶠ z in 𝓝 0, z ∈ cut → nome (tau z) = z^m * a z

theorem exists_expansion : Nonempty Expansion := by
  obtain ⟨m,a,hm,ha,h₀,he⟩ := order_nome
  exact ⟨⟨m,hm,a,ha,h₀,he⟩⟩

theorem analytic_of_nonreal {f F : ℂ → ℂ} {x : ℂ} (ha : AnalyticAt ℂ F x)
    (hc : ∀ᶠ t in 𝓝 x, t ≠ x → ContinuousAt f t) (he : f x = F x)
    (h : ∀ᶠ t in 𝓝 x, t.im ≠ 0 → f t = F t) : AnalyticAt ℂ f x := by
  apply ha.congr
  filter_upwards [hc,ha.eventually_analyticAt,h.eventually_nhds] with t hc ha ht
  by_cases hn : t = x
  · rw [hn,he]
  exact (eq_of_nonreal (hc hn) ha.continuousAt ht).symm

namespace Expansion

variable (E : Expansion) {x : ℂ}

def q (x : ℂ) := x^E.m * E.a x

@[simp] theorem q_zero : E.q 0 = 0 := by simp [q,E.pos.ne']

theorem analytic_q : AnalyticAt ℂ E.q 0 := (analyticAt_id.pow _).mul E.analytic

theorem analytic_unit_pow (k : ℕ) (hk : k ≠ 0) : AnalyticAt ℂ (fun x => unit (E.q x ^ k)) 0 :=
  (analytic_unit (q := 0) (by simp)).comp_of_eq (E.analytic_q.pow k) (by simp [hk])

def normalized (x : ℂ) :=
  if x = 0 then 4096 * E.a 0 ^ 2 else if x = 1 then (E.a 0)⁻¹
  else quotient x * (1 - x)^E.m / (x^E.m)^2

theorem normalized_off (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    E.normalized x = quotient x * (1-x)^E.m / (x^E.m)^2 := by simp [normalized,h₀,h₁]

theorem analytic_normalized_off (h₀ : x ≠ 0) (h₁ : x ≠ 1) : AnalyticAt ℂ E.normalized x := by
  have hh : AnalyticAt ℂ (fun x => quotient x * (1-x)^E.m / (x^E.m)^2) x :=
    ((analytic_quotient h₀ h₁).mul (analytic_S.pow _)).div ((analyticAt_id.pow _).pow _)
      (pow_ne_zero _ (pow_ne_zero _ h₀))
  apply hh.congr
  filter_upwards [eventually_ne_nhds h₀,eventually_ne_nhds h₁] with t ht hu
  exact (E.normalized_off ht hu).symm

theorem analytic_zero : AnalyticAt ℂ E.normalized 0 := by
  let F := fun x => (4096 * E.a x ^ 2 * unit (E.q x ^ 4) / unit (E.q x ^ 2)) * (1-x)^E.m
  have ha : AnalyticAt ℂ F 0 :=
    (((analyticAt_const.mul (E.analytic.pow 2)).mul (E.analytic_unit_pow 4 (by decide))).div
      (E.analytic_unit_pow 2 (by decide)) (by simp)).mul (analytic_S.pow E.m)
  apply analytic_of_nonreal ha
  · filter_upwards [eventually_ne_nhds (zero_ne_one : (0:ℂ) ≠ 1)] with t ht hn
    exact (E.analytic_normalized_off hn ht).continuousAt
  · simp [normalized,F]
  filter_upwards [E.eqn] with t ht hn
  have h₀ := nonreal_ne_zero hn
  have hp : 0 < (tau t).im := Patch.middle.positive_value (cut_nonreal hn)
  rw [E.normalized_off h₀ (nonreal_ne_one hn),quotient_nonreal hn,h_eq hp,ht (cut_nonreal hn)]
  unfold F q
  field_simp

theorem analytic_one : AnalyticAt ℂ E.normalized 1 := by
  let F := fun x => unit (E.q x) / (E.a x * unit (E.q x ^ 2)) / ((1-x)^E.m)^2
  have hu : AnalyticAt ℂ (fun x => unit (E.q x)) 0 :=
    (analytic_unit (q := 0) (by simp)).comp_of_eq E.analytic_q E.q_zero
  have ha : AnalyticAt ℂ F 0 :=
    (hu.div (E.analytic.mul (E.analytic_unit_pow 2 (by decide))) (by simpa using E.ne)).div
      ((analytic_S.pow E.m).pow 2) (by simp)
  have hh : AnalyticAt ℂ (E.normalized ∘ S) 0 := by
    apply analytic_of_nonreal ha
    · filter_upwards [eventually_ne_nhds (zero_ne_one : (0:ℂ) ≠ 1)] with t ht hn
      exact ((E.analytic_normalized_off (x := S t) (sub_ne_zero.mpr ht.symm)
        (by simpa [S] using hn)).comp analytic_S).continuousAt
    · simp [normalized,F,S]
    filter_upwards [E.eqn] with t ht hn
    have h₀ := nonreal_ne_zero hn
    have hs : (S t).im ≠ 0 := by simpa [S_im] using hn
    have hp : 0 < (tau t).im := Patch.middle.positive_value (cut_nonreal hn)
    rw [comp_apply,E.normalized_off (nonreal_ne_zero hs) (nonreal_ne_one hs),quotient_nonreal hs,
      tau_S (cut_nonreal hn),h_neg_inv hp,g_eq hp,ht (cut_nonreal hn)]
    unfold F q S
    rw [sub_sub_cancel]
    field_simp
  exact (hh.comp_of_eq (analytic_S (z := 1)) (by simp [S])).congr (.of_forall fun _ => by simp [S_S])

theorem analytic_normalized (x : ℂ) : AnalyticAt ℂ E.normalized x := by
  by_cases h₀ : x = 0
  · exact h₀.symm ▸ E.analytic_zero
  by_cases h₁ : x = 1
  · exact h₁.symm ▸ E.analytic_one
  exact E.analytic_normalized_off h₀ h₁

end Expansion
end
end ZilberPink.Legendre.Delta
