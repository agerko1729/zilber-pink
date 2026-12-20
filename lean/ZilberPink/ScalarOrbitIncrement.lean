import ZilberPink.ScalarOrbitDifferences

/-! The same scalar trace detects every subsequent digit under repeated squaring. -/

namespace ZilberPink.ScalarOrbit

open Set Filter Function Arithmetic Trace
open scoped Topology
noncomputable section

variable {r : ℕ} {G Γ Y : Type} [Group G] [Group Γ] [Group Y] [TopologicalSpace Y]

abbrev traceFn (ρ : Rep Y r) (y : Y) : ℤ_[2] := (ρ y).trace

variable (α : Γ →* MulAut Y) (hc : ∀ b, Continuous (α b)) (ρ : Rep Y r)
    (ht : Continuous (traceFn ρ))
local notation "χ" => traceFn ρ

def Agrees (b : Γ) (n : ℕ) : Prop := ∀ y, red n (χ (α b y)) = red n (χ y)

def Moves (b : Γ) (n : ℕ) (y : Y) : Prop :=
  Agrees α ρ b n ∧ red (n+1) (χ (α b y)) ≠ red (n+1) (χ y)

include hc ht in
theorem exists_move (i : G →* Y) (hd : DenseRange i) {S : Set G} (hg : Submonoid.closure S = ⊤)
    {b : Γ} (hb : χ ∘ α b ≠ χ) : ∃ w ∈ Energy.tests S (2*r^2), ∃ n, Moves α ρ b n (i w) := by
  obtain ⟨n,hn,he⟩ := exists_depth hb
  by_contra! h
  apply he
  change red (n+1) ∘ (χ ∘ α b) = red (n+1) ∘ χ
  apply hd.equalizer ((continuous_red _).comp (ht.comp (hc _))) ((continuous_red _).comp ht)
  funext w
  apply ShortWords.trace_eq_mod (red (n+1)) ((ρ.comp (α b).toMonoidHom).comp i) (ρ.comp i) hg _ w
  intro t ht'
  by_contra hh
  exact h t ht' n ⟨congrFun hn,hh⟩

include ht in
theorem increment {g b : Γ} (hg : g ∈ (perm α hc r).ker)
    {n : ℕ} (hb : Agrees α ρ b n) (y : Y) :
    red (n+2) (χ (α (b*g) y) - χ (α g y)) = red (n+2) (χ (α b y) - χ y) := by
  have h (y : Y) : (2:ℤ_[2])^n ∣ χ (α b y) - χ y := by
    rw [←red_zero_iff,map_sub,sub_eq_zero]
    exact hb y
  choose f hf using h
  have hct : Continuous f := continuous_divided n (by
    simp only [←hf]
    exact (ht.comp (hc b)).sub ht)
  have hmem : red 2 ∘ f ∈ differences Y r :=
    ⟨ρ.comp (α b).toMonoidHom,ρ,n,f,hct,fun t => (hf t).symm,fun _ => rfl⟩
  rw [map_mul]
  change red (n+2) (χ (α b (α g y)) - χ (α g y)) = _
  rw [hf,hf]
  exact scaled_red n 2 (invariant α hc hg hmem y)

include ht in
theorem square {b : Γ} (hb : b ∈ (perm α hc r).ker) {n : ℕ} {y : Y}
    (h : Moves α ρ b n y) : Moves α ρ (b^2) (n+1) y := by
  have he (x : Y) : red (n+2) (χ (α (b^2) x) - χ x) = red (n+2) (2*(χ (α b x) - χ x)) := by
    rw [pow_two,← sub_add_sub_cancel (χ (α (b*b) x)) (χ (α b x)) (χ x),map_add,
      increment α hc ρ ht hb h.1,two_mul,map_add]
  have he' (x : Y) (k : ℕ) (hk : k ≤ n+1) :
      red (k+1) (χ (α (b^2) x)) = red (k+1) (χ x) ↔ red k (χ (α b x)) = red k (χ x) := by
    rw [← sub_eq_zero,← map_sub,lower_precision (Nat.succ_le_succ hk) (he x),double_precision,map_sub,sub_eq_zero]
  exact ⟨fun x => (he' x n (by omega)).mpr (h.1 x), (he' y (n+1) le_rfl).not.mpr h.2⟩

include ht in
theorem powers {b : Γ} (hb : b ∈ (perm α hc r).ker) {n : ℕ} {y : Y}
    (h : Moves α ρ b n y) (k : ℕ) : Moves α ρ (b^(2^k)) (n+k) y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,pow_mul,←Nat.add_assoc]
    exact square α hc ρ ht ((perm α hc r).ker.pow_mem hb _) ih

end
end ZilberPink.ScalarOrbit
