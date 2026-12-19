import ZilberPink.GramLeakLetter

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover FrameTaylor Matrix
variable {P : Finset ℂ} {n : ℕ} {M : Model P n}
    {G : Type} [Group G] {D : ArithmeticFrame.Deck M G} {h : M.IsArithmetic}
    (A : ArithmeticFrame.Frame D h) {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    (x y : M.Ω) (d l : ℕ)

open CauchyGate

/-- An end-to-end estimate for the genuine doubled operator, with
no shortness, inverse-word or spectral-tail assumption. -/
theorem gate_stability [Nonempty I] (m : ℕ) (a R J : ℝ) (hd : 0 < d) (hm : 0 < m)
    (ha : 0 < a) (hR : 1 ≤ R) (X Y : ℕ → Frame I) (s t : List (Step M I))
    (hx : X s.length = X 0) (hy : Y t.length = X 0) (h₀ : Y 0 = X 0)
    (hs : testedWord A ρ d m a R J X s) (ht : testedWord A ρ d m a R J Y t) :
    let U := gate (product A ρ d (m*d) s) (product A ρ d (m*d) t)
    let F := double (copies d (X 0))
    leak U⁻¹ F F = leak U F F ∧
      a*leak U F F / ((d:ℝ)*Fintype.card I) ≤
        (2*s.length+t.length:ℕ)*perMode d m a R J + a*(11*Real.log 3/2) := by
  have hh := cauchy_loops A ρ d (m*d) s t (copies d ∘ X) (copies d ∘ Y)
    (congrArg (copies d) hx) (congrArg (copies d) hy) (congrArg (copies d) h₀)
  refine ⟨hh.1,?_⟩
  have hc : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h₁ := word_bound A ρ d m a R J ha hR hd hm X s hs
  have h₂ := word_bound A ρ d m a R J ha hR hd hm Y t ht
  have h := mul_le_mul_of_nonneg_left hh.2 ha.le
  simp only [slack,Function.comp_apply,Modes,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h
  apply (div_le_iff₀ (mul_pos hd' hc)).mpr
  push_cast
  linarith only [h,h₁,h₂]

/-- If E bounds the meromorphic cost in the chosen units, the
mode balance gives decay after division by the signal scale k*u. -/
theorem scale_limit {α : Type} {f : Filter α} {V a k u E ε η : α → ℝ}
    {c K b : ℝ} (hK : 0 ≤ K) (hη : Tendsto η f (𝓝 0))
    (hε : Tendsto (fun i => ε i/η i) f (𝓝 0)) (ha : Tendsto (fun i => a i/(k i*u i)) f (𝓝 0))
    (hv : ∀ᶠ i in f, 0 < k i*u i ∧ 0 ≤ V i ∧ V i ≤ K*E i + a i*b ∧
      E i/(k i*u i) ≤ ε i/η i + 2*c*η i) : Tendsto (fun i => V i/(k i*u i)) f (𝓝 0) := by
  have hL : Tendsto (fun i => K*(ε i/η i + 2*c*η i) + a i/(k i*u i)*b) f (𝓝 0) := by
    simpa using ((hε.add (hη.const_mul (2*c))).const_mul K).add (ha.mul_const b)
  refine squeeze_zero' (hv.mono fun _ h => div_nonneg h.2.1 h.1.le) ?_ hL
  filter_upwards [hv] with i hi
  calc
    _ ≤ (K*E i+a i*b)/(k i*u i) := div_le_div_of_nonneg_right hi.2.2.1 hi.1.le
    _ = K*(E i/(k i*u i))+a i/(k i*u i)*b := by ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hi.2.2.2 hK) _

end
end ZilberPink.GramLeak
