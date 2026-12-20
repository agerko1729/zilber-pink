import ZilberPink.PoleSpectrumRatios

/-!
# A fixed rational expression encoding complex coefficients by real sites
-/

namespace ZilberPink.ScottMotion.RealSites.PoleData

open Set Function Coordinates
noncomputable section

variable {P Q : Finset ℂ} {D : ℝ}

abbrev Label := Bool × Bool × Bool

def ratio (u : Label → ℂ) (i j : Bool) := u (i,j,false) / u (i,j,true)^2

def value (u : Label → ℂ) : ℂ :=
  ratio u false false - ratio u false true + (ratio u true false - ratio u true true) * Complex.I

private def parts (z : ℂ) (i j : Bool) :=
  let x := if i then z.im else z.re
  if j then 1+|x| else 1+|x|+x

private theorem parts_pos (z : ℂ) (i j : Bool) : 0 < parts z i j := by
  let x := if i then z.im else z.re
  change 0 < if j then 1+|x| else 1+|x|+x
  split_ifs
  · positivity
  linarith only [neg_le_abs x]

private theorem value_parts {u : Label → ℂ} {z : ℂ} (h : ∀ i j, ratio u i j = parts z i j) : value u = z := by
  unfold value
  simp only [h,parts,Bool.false_eq_true,ite_true,ite_false,Complex.ofReal_add,add_sub_cancel_left]
  exact Complex.re_add_im z

variable {α : Type}

private theorem Config.ratios (hp : Config D P) (hD : 0 < D) (hd : D ≤ 1)
    (f : α → ℝ) (hf : ∀ i, 0 < f i) (S : Finset α) :
    ∃ Q : Finset ℂ, P ⊆ Q ∧ Config D Q ∧ S.card ≤ Q.card ∧
      ∀ i ∈ S, ∃ u ∈ Q, ∃ v ∈ Q, u ≠ 0 ∧ v ≠ 0 ∧ u/v^2 = (f i:ℂ) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨P,fun _ hz => hz,hp,Nat.zero_le _,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨Q,hs,hq,hn,hk⟩ := ih
    obtain ⟨T,ht,hT,he,hu⟩ := hq.encode_ratio hD hd (hf i)
    refine ⟨T,hs.trans ht,hT,by rw [Finset.card_insert_of_notMem hi];omega,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hu
    obtain ⟨u,h₁,v,h₂,h₃⟩ := hk j hj
    exact ⟨u,ht h₁,v,ht h₂,h₃⟩

theorem Config.table [Fintype α] (hp : Config D P) (hD : 0 < D) (hd : D ≤ 1) (f : α → ℂ) :
    ∃ Q : Finset ℂ, P ⊆ Q ∧ Config D Q ∧ Fintype.card α ≤ Q.card ∧
      ∃ u : α → Label → ℂ, (∀ i j, u i j ∈ Q ∧ u i j ≠ 0) ∧ ∀ i, value (u i) = f i := by
  classical
  let g := fun t : α × Bool × Bool => parts (f t.1) t.2.1 t.2.2
  obtain ⟨Q,hs,hq,hn,hk⟩ := hp.ratios hD hd g (fun _ => parts_pos _ _ _) Finset.univ
  have he : Fintype.card α ≤ Q.card := by
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_bool] at hn
    omega
  choose x hx y hy hm hm' hh using fun i => hk i (Finset.mem_univ i)
  let u := fun i (t : Label) => if t.2.2 then y (i,t.1,t.2.1) else x (i,t.1,t.2.1)
  refine ⟨Q,hs,hq,he,u,?_,?_⟩
  · intro i j
    unfold u
    split_ifs
    · exact ⟨hy _,hm' _⟩
    exact ⟨hx _,hm _⟩
  exact fun i => value_parts (fun a b => hh (i,a,b))

theorem value_act (σ : ArithmeticAut) (u : Label → ℂ) : value (σ ∘ u) = σ (value u) := by
  have hi : IsAlgebraic ℚ Complex.I := IsAlgebraic.of_pow (by decide : 0 < 2) (by
    rw [Complex.I_sq];exact isAlgebraic_one.neg)
  simp only [value,ratio,map_add,map_sub,map_div₀,map_pow,map_mul,Function.comp_apply,σ.fix hi]

end
end ZilberPink.ScottMotion.RealSites.PoleData
