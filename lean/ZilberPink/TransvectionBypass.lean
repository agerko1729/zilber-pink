import ZilberPink.YPLine

/-!
# Two small paths on opposite sides of a puncture
-/

namespace ZilberPink.Coordinates.AffineLine

open Function Set Filter
open scoped unitInterval Topology
noncomputable section

def crossing (b : Bool) (t : ℝ) : ℂ :=
  (if b then 1 else -1) * (↑(1-(1-2*t)^2 : ℝ) : ℂ) + ((1-2*t:ℝ):ℂ)*Complex.I

theorem crossing_real {b : Bool} {t : ℝ} (h : (crossing b t).im = 0) :
    crossing b t = if b then 1 else -1 := by
  have he : 1-2*t = 0 := by
    cases b <;> simpa only [crossing,Bool.false_eq_true,↓reduceIte,one_mul,neg_mul,Complex.add_im,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,Complex.neg_im,
      mul_one,mul_zero,neg_zero,add_zero,zero_add] using h
  simp [crossing,he]

theorem crossing_ne_zero (b : Bool) (t : ℝ) : crossing b t ≠ 0 := by
  intro h
  have he := crossing_real (congrArg Complex.im h)
  rw [h] at he
  cases b <;> simp at he

theorem exists_crossings (P : Finset ℂ) (p : ℂ) {a : ℂ} (ha : a ≠ 0) {Q : ℂ → Prop}
    (hQ : ∀ᶠ z in 𝓝 p, Q z) :
    ∃ (ε : ℝ) (x y : Space P), 0 < ε ∧ ε < 1 ∧ coord x = p + ε*Complex.I/a ∧
      coord y = p - ε*Complex.I/a ∧ ∀ b : Bool, ∃ γ : Path ((model P).point x) ((model P).point y),
        ∀ t, coord ((model P).value (γ t)) = p + ε*crossing b t.val/a ∧ Q (coord ((model P).value (γ t))) := by
  classical
  have hp : ∀ᶠ z in 𝓝 p, z ∉ P.erase p ∧ Q z :=
    ((P.erase p).finite_toSet.isClosed.isOpen_compl.eventually_mem (by simp)).and hQ
  let f := fun (b : Bool) (ε : ℝ) (t : I) => p + ε*crossing b t.val/a
  have hc (b : Bool) : Continuous (fun u : ℝ × I => f b u.1 u.2) := by
    unfold f crossing
    fun_prop
  have he (b : Bool) : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ t ∈ (univ : Set I), f b ε t ∉ P.erase p ∧ Q (f b ε t) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have ht : Tendsto (fun u : ℝ × I => f b u.1 u.2) (𝓝 (0,t)) (𝓝 p) := by
      simpa only [f,Complex.ofReal_zero,zero_mul,zero_div,add_zero] using (hc b).tendsto (0,t)
    exact ht.eventually hp
  obtain ⟨ε,hε,h₁,hh⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    ((eventually_lt_nhds zero_lt_one).and (eventually_all.mpr he))).exists
  have hi (b : Bool) (t : I) : f b ε t ∉ P := by
    intro h
    apply (hh b t (mem_univ _)).1
    refine Finset.mem_erase.mpr ⟨?_,h⟩
    intro he
    have hn := div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne') (crossing_ne_zero b t.val)) ha
    exact hn (add_eq_left.mp he)
  have h₀ (b : Bool) : f b ε 0 = p + ε*Complex.I/a := by simp [f,crossing]
  have h₂ (b : Bool) : f b ε 1 = p - ε*Complex.I/a := by norm_num [f,crossing,sub_eq_add_neg,neg_div]
  let x := of (f true ε 0) (hi true 0)
  let y := of (f true ε 1) (hi true 1)
  refine ⟨ε,x,y,hε,h₁,h₀ true,h₂ true,fun b => ?_⟩
  let γ : Path ((model P).point x) ((model P).point y) := {
    toFun := fun t => classicalLine P ⟨f b ε t,hi b t⟩
    continuous_toFun := (classicalLine P).continuous.comp
      (((hc b).comp (continuous_const.prodMk continuous_id)).subtype_mk _)
    source' := congrArg (model P).point (coord_injective ((h₀ b).trans (h₀ true).symm))
    target' := congrArg (model P).point (coord_injective ((h₂ b).trans (h₂ true).symm)) }
  exact ⟨γ,fun t => ⟨rfl,(hh b t (mem_univ _)).2⟩⟩

end
end ZilberPink.Coordinates.AffineLine
