import ZilberPink.CMParameter

/-!
# Corresponding coefficients in two cusp expansions

The field automorphism is applied to the coefficients after taking
limits. It is never applied as a continuous map of the complex plane.
-/

namespace ZilberPink.Legendre.CM

open Filter
open scoped Topology
noncomputable section

def PairedJet (q : ℂ → ℂ) (σ : ℂ ≃+* ℂ) : ℕ → (ℂ → ℂ) → (ℂ → ℂ) → Prop
  | 0, _, _ => True
  | n+1, f, g => ∃ c : ℂ, Tendsto f cusp (𝓝 c) ∧ Tendsto g cusp (𝓝 (σ c)) ∧
      PairedJet q σ n (tail q f c) (tail q g (σ c))

def Paired (q : ℂ → ℂ) (σ : ℂ ≃+* ℂ) (f g : ℂ → ℂ) : Prop := ∀ n, PairedJet q σ n f g

namespace PairedJet

variable {q f g F G : ℂ → ℂ} {σ : ℂ ≃+* ℂ} {n : ℕ}

theorem congr' (h : PairedJet q σ n f g) (hf : f =ᶠ[cusp] F) (hg : g =ᶠ[cusp] G) :
    PairedJet q σ n F G := by
  induction n generalizing f g F G with
  | zero => trivial
  | succ n ih =>
    obtain ⟨c,ha,hb,hc⟩ := h
    exact ⟨c,ha.congr' hf,hb.congr' hg,
      ih hc (hf.mono fun _ hx => by simp [tail,hx]) (hg.mono fun _ hx => by simp [tail,hx])⟩

theorem lower (h : PairedJet q σ (n+1) f g) : PairedJet q σ n f g := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    obtain ⟨c,ha,hb,hc⟩ := h
    exact ⟨c,ha,hb,ih hc⟩

theorem const (c : ℂ) (n : ℕ) : PairedJet q σ n (fun _ => c) (fun _ => σ c) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    refine ⟨c,tendsto_const_nhds,tendsto_const_nhds,(ih 0).congr' ?_ ?_⟩ <;>
      exact .of_forall fun _ => by simp [tail]

theorem add (h : PairedJet q σ n f g) (k : PairedJet q σ n F G) :
    PairedJet q σ n (fun z => f z+F z) (fun z => g z+G z) := by
  induction n generalizing f g F G with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,ha,hb,hc⟩ := h
    obtain ⟨b,hd,he,hf⟩ := k
    refine ⟨a+b,ha.add hd,by rw [map_add]; exact hb.add he,?_⟩
    rw [map_add]
    apply (ih hc hf).congr' <;> exact .of_forall fun _ => by unfold tail; ring

theorem mul (h : PairedJet q σ n f g) (k : PairedJet q σ n F G) :
    PairedJet q σ n (fun z => f z*F z) (fun z => g z*G z) := by
  induction n generalizing f g F G with
  | zero => trivial
  | succ n ih =>
    have hk := k.lower
    obtain ⟨a,ha,hb,hc⟩ := h
    obtain ⟨b,hd,he,hf⟩ := k
    refine ⟨a*b,ha.mul hd,by rw [map_mul]; exact hb.mul he,?_⟩
    rw [map_mul]
    apply ((ih hc hk).add (ih (const a n) hf)).congr' <;>
      exact .of_forall fun _ => by unfold tail; ring

theorem vanishing (ht : Tendsto q cusp (𝓝 0)) (hne : ∀ z, q z ≠ 0)
    (hf : Tendsto (fun z => f z / q z ^ n) cusp (𝓝 0))
    (hg : Tendsto (fun z => g z / q z ^ n) cusp (𝓝 0)) : PairedJet q σ (n+1) f g := by
  have hv (j : ℕ) (v : ℂ → ℂ) (h : Tendsto (fun z => v z / q z ^ j) cusp (𝓝 0)) :
      Tendsto v cusp (𝓝 0) := by
    have hu := h.mul (ht.pow j)
    rw [zero_mul] at hu
    exact hu.congr' (.of_forall fun z => div_mul_cancel₀ _ (pow_ne_zero _ (hne z)))
  induction n generalizing f g with
  | zero => exact ⟨0,hv _ _ hf,by rw [map_zero]; exact hv _ _ hg,trivial⟩
  | succ n ih =>
    refine ⟨0,hv _ _ hf,by rw [map_zero]; exact hv _ _ hg,?_⟩
    rw [map_zero]
    refine ih (hf.congr' ?_) (hg.congr' ?_) <;>
      exact .of_forall fun _ => by simp only [tail,sub_zero,div_div,pow_succ']

end PairedJet
end
end ZilberPink.Legendre.CM
