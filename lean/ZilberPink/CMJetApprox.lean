import ZilberPink.CMSeries

/-!
# Approximation to each finite order and changes of the cusp parameter
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace CM

variable {X Y : Type} {l : Filter X} {L : Filter Y} {q f g : X → ℂ}

theorem Jet.vanishing (ht : Tendsto q l (𝓝 0)) (hne : ∀ᶠ x in l, q x ≠ 0) (n : ℕ)
    (h : Tendsto (fun x => f x / q x ^ n) l (𝓝 0)) : Jet l q (n+1) f := by
  induction n generalizing f with
  | zero => exact ⟨0,O.zero_mem,by simpa using h,trivial⟩
  | succ n ih =>
    have hf : Tendsto f l (𝓝 0) := by
      have he := h.mul (ht.pow (n+1))
      rw [zero_mul] at he
      exact he.congr' (hne.mono fun x hx => div_mul_cancel₀ _ (pow_ne_zero _ hx))
    refine ⟨0,O.zero_mem,hf,ih (h.congr' ?_)⟩
    exact .of_forall fun _ => by simp only [tail,sub_zero,div_div,pow_succ']

theorem Expansion.of_approx (ht : Tendsto q l (𝓝 0)) (hne : ∀ᶠ x in l, q x ≠ 0)
    (h : ∀ n : ℕ, ∃ g : X → ℂ, Expansion l q g ∧ Tendsto (fun x => (f x - g x) / q x ^ n) l (𝓝 0)) :
    Expansion l q f := by
  intro n
  obtain ⟨g,hg,hv⟩ := h n
  have he := (Jet.vanishing ht hne n hv).lower.add (hg n)
  simpa only [sub_add_cancel] using he

/-- The new parameter is a multiple of the old by an integral series. -/
theorem Expansion.comp {F v : Y → ℂ} {s : X → Y} (h : Expansion L v F) (hs : Tendsto s l L)
    (hg : Expansion l q g) (he : ∀ᶠ x in l, v (s x) = q x * g x ∧ v (s x) ≠ 0) :
    Expansion l q (F ∘ s) := by
  have H (n : ℕ) (G : Y → ℂ) (hj : Jet L v n G) : Jet l q n (G ∘ s) := by
    induction n generalizing G with
    | zero => trivial
    | succ n ih =>
      obtain ⟨c,hc,hv,hj⟩ := hj
      refine ⟨c,hc,hv.comp hs,((ih _ hj).mul (hg n)).congr' ?_⟩
      filter_upwards [he] with x hx
      obtain ⟨hq,hg'⟩ := mul_ne_zero_iff.mp (hx.1 ▸ hx.2)
      dsimp only [Function.comp_apply,tail]
      rw [hx.1]
      field_simp
  exact fun n => H n F (h n)

end CM
end
end ZilberPink.Legendre
