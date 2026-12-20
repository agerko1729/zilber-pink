import ZilberPink.ScalarOrbitIncrement
import ZilberPink.ArithmeticTraceBound

/-! A uniform index bound and a single ordinary word detecting every missing lift. -/

namespace ZilberPink.ScalarOrbit

open Set Filter Function Arithmetic Trace
open scoped Topology
noncomputable section

variable {r : ℕ} {G Γ Y : Type} [Group G] [Group Γ] [Group Y] [TopologicalSpace Y]

variable (α : Γ →* MulAut Y) (hc : ∀ b, Continuous (α b)) (ρ : Rep Y r)
    (ht : Continuous (traceFn ρ))
local notation "χ" => traceFn ρ

/-- One extra digit at one scalar reading, only on the subgroup
fixing the whole trace at the initial precision. -/
def Lifts (y : Y) (n : ℕ) : Prop :=
  ∀ b, Agrees α ρ b n → red (n+1) (χ (α b y)) = red (n+1) (χ y)

omit [TopologicalSpace Y] in
theorem lifts_of_finite (h : (traceOrbit α χ).Finite) (y : Y) :
    ∀ᶠ n in atTop, Lifts α ρ y n := by
  have he (f : Y → ℤ_[2]) : ∀ᶠ n in atTop, red n (f y) = red n (χ y) → f y = χ y := by
    by_cases ha : f y = χ y
    · exact Eventually.of_forall fun _ _ => ha
    filter_upwards [eventually_gt_atTop (f y - χ y).valuation] with n hn hb
    exact (hn.not_ge ((precision_iff ha n).mp hb)).elim
  filter_upwards [(eventually_all_finite h).mpr fun f _ => he f] with n hn b hb
  exact congrArg (red _) (hn _ ⟨b,rfl⟩ (hb y))

variable (i : G →* Y) (hd : DenseRange i) {S : Set G} (hg : Submonoid.closure S = ⊤)
    (hs : S.Finite)

include ht hd hg in
theorem fixes_of_lifts (he : ∀ w ∈ Energy.tests S (2*r^2), ∃ᶠ n in atTop, Lifts α ρ (i w) n)
    (b : Γ) (hb : b ∈ (perm α hc r).ker) (y : Y) : χ (α b y) = χ y := by
  by_contra h
  obtain ⟨w,hw,n,hn⟩ := exists_move α hc ρ ht i hd hg (b := b) (fun h' => h (congrFun h' y))
  obtain ⟨k,hk,hk'⟩ := ((he w hw).and_eventually (eventually_ge_atTop n)).exists
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk'
  have hm := powers α hc ρ ht hb hn d
  exact hm.2 (hk _ hm.1)

include hc ht hd hg hs in
theorem finite_iff_lifts :
    (traceOrbit α χ).Finite ↔ ∀ w ∈ Energy.tests S (2*r^2), ∃ᶠ n in atTop, Lifts α ρ (i w) n := by
  refine ⟨fun h w _ => (lifts_of_finite α ρ h _).frequently,fun he => ?_⟩
  haveI := (index_bound i hd hg α hc hs r).1
  exact (Coordinates.finite_trace_of_fixed α χ _ (fixes_of_lifts α hc ρ ht i hd hg he)).1

include hc ht hd hg hs in
theorem orbit_bound (h : (traceOrbit α χ).Finite) :
    (traceOrbit α χ).ncard ≤ (4^(Energy.tests S (4*r^2)).ncard).factorial := by
  have hI := index_bound i hd hg α hc hs r
  haveI := hI.1
  exact (Coordinates.finite_trace_of_fixed α χ _
    (fixes_of_lifts α hc ρ ht i hd hg (fun w _ => (lifts_of_finite α ρ h (i w)).frequently))).2.trans hI.2

include ht hd hg hs in
theorem exists_moving_word (h : ¬(traceOrbit α χ).Finite) :
    ∃ w ∈ Energy.tests S (2*r^2), ∃ b ∈ (perm α hc r).ker, ∃ n, Moves α ρ b n (i w) := by
  haveI := (index_bound i hd hg α hc hs r).1
  have hn : ¬ ∀ b ∈ (perm α hc r).ker, ∀ y, χ (α b y) = χ y :=
    fun hh => h (Coordinates.finite_trace_of_fixed α χ _ hh).1
  push Not at hn
  obtain ⟨b,hb,y,hy⟩ := hn
  obtain ⟨w,hw,n,hn⟩ := exists_move α hc ρ ht i hd hg (b := b) (fun h' => hy (congrFun h' y))
  exact ⟨w,hw,b,hb,n,hn⟩

end
end ZilberPink.ScalarOrbit
