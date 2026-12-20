import ZilberPink.ScalarOrbitBall

/-! A wordwise scalar sparsity test with independent precision schedules. -/

namespace ZilberPink.ScalarOrbit

open Set Filter Function Arithmetic Trace
open scoped Topology
noncomputable section

variable {r : ℕ} {G Γ Y : Type} [Group G] [Group Γ] [Group Y] [TopologicalSpace Y]

variable (α : Γ →* MulAut Y) (hc : ∀ b, Continuous (α b)) (ρ : Rep Y r)
    (ht : Continuous (traceFn ρ))
local notation "χ" => traceFn ρ
variable (i : G →* Y) (hd : DenseRange i) {S : Set G} (hg : Submonoid.closure S = ⊤)
    (hs : S.Finite)

include hc ht hd hg in
theorem agrees_iff (b : Γ) (n : ℕ) :
    Agrees α ρ b n ↔ ∀ w ∈ Energy.tests S (2*r^2), red n (χ (α b (i w))) = red n (χ (i w)) := by
  refine ⟨fun h w _ => h (i w),fun h => ?_⟩
  have he : red n ∘ χ ∘ α b = red n ∘ χ := by
    apply hd.equalizer ((continuous_red _).comp (ht.comp (hc _))) ((continuous_red _).comp ht)
    exact funext fun w => ShortWords.trace_eq_mod (red n) ((ρ.comp (α b).toMonoidHom).comp i) (ρ.comp i) hg h w
  exact congrFun he

omit [TopologicalSpace Y] in
theorem count_le (h : (traceOrbit α χ).Finite) (y : Y) (m : ℕ) :
    (readings α ρ y m).ncard ≤ (traceOrbit α χ).ncard := by
  have he : readings α ρ y m = (fun f => red m (f y)) '' traceOrbit α χ :=
    range_comp (fun f : Y → ℤ_[2] => red m (f y)) (fun b : Γ => χ ∘ α b)
  rw [he]
  exact ncard_image_le h

include hc ht hd hg hs in
theorem infinite_readings (h : ¬ (traceOrbit α χ).Finite) :
    ∃ w ∈ Energy.tests S (2*r^2), ∃ n, ∀ m, 2^m ≤ 2^n * (readings α ρ (i w) m).ncard := by
  obtain ⟨w,hw,b,hb,n,hn⟩ := exists_moving_word α hc ρ ht i hd hg hs h
  refine ⟨w,hw,n,fun m => ?_⟩
  rcases le_total n m with hm | hm
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    nth_rw 1 [pow_add]
    exact Nat.mul_le_mul_left _ (count_readings α hc ρ ht hb hn k)
  have he : (readings α ρ (i w) m).Nonempty := range_nonempty _
  exact (Nat.pow_le_pow_right (by decide) hm).trans (Nat.le_mul_of_pos_right _ he.ncard_pos)

include hc ht hd hg hs in
/-- The scalar residue sets need not satisfy this test at common precisions. -/
theorem finite_iff_sparse :
    (traceOrbit α χ).Finite ↔ ∀ w ∈ Energy.tests S (2*r^2),
      ∀ A : ℕ, ∃ m, A * (readings α ρ (i w) m).ncard < 2^m := by
  constructor
  · intro h w _ A
    exact ⟨A*(traceOrbit α χ).ncard,
      (Nat.mul_le_mul_left _ (count_le α ρ h _ _)).trans_lt Nat.lt_two_pow_self⟩
  intro h
  by_contra he
  obtain ⟨w,hw,n,hn⟩ := infinite_readings α hc ρ ht i hd hg hs he
  obtain ⟨m,hm⟩ := h w hw (2^n)
  exact hm.not_ge (hn m)

omit [TopologicalSpace Y] in
theorem map_orbit {L K : Type} (f : K → L) (hf : Injective f) (u : Y → K) :
    ((traceOrbit α (f ∘ u)).Finite ↔ (traceOrbit α u).Finite) ∧
      (traceOrbit α (f ∘ u)).ncard = (traceOrbit α u).ncard := by
  let F := fun h : Y → K => f ∘ h
  have hi : Injective F := fun _ _ h => funext fun y => hf (congrFun h y)
  have he : traceOrbit α (f ∘ u) = F '' traceOrbit α u := range_comp F (fun b : Γ => u ∘ α b)
  rw [he]
  exact ⟨⟨Finite.of_injOn (mapsTo_image F _) hi.injOn,fun h => h.image F⟩,ncard_image_of_injective _ hi⟩

end
end ZilberPink.ScalarOrbit
