import ZilberPink.WeilReturnCriterion

/-!
# An explicit precision schedule for trace returns

If there are q ordinary word tests, at precision 2(q+1)n
require a fraction at least 2⁻ⁿ of the distinct reduced
translates to pass all tests with integer values of size
at most 2ⁿ. Infinitely many such n suffice.
-/

namespace ZilberPink.Trace.ShortWords

open Set Filter Arithmetic
noncomputable section

variable {G Γ : Type} [Group G] [Group Γ] {r : ℕ} (ρ : G →* Matrix (Fin r) (Fin r) ℤ)
    (α : Γ →* MulAut (Completion G)) (hc : ∀ g, Continuous (α g)) {S : Set G}
    (hg : Submonoid.closure S = ⊤) (hS : S.Finite)
    (hρ : (matrixRep (castRep ρ ℂ)).IsSemisimpleRepresentation)

def precision (S : Set G) (r n : ℕ) : ℕ := 2*((Energy.tests S (2*r^2)).ncard+1)*n

def Passes (S : Set G) (n : ℕ) : Prop :=
  let m := precision S r n
  (reducedConjugates ρ α m).ncard ≤ 2^n*(smallValues ρ α S m (2^n)).ncard

theorem rate_bound (q A n : ℕ) (hn : A+2 ≤ n) :
    A*2^n*(2*2^n+1)^q < 2^(2*(q+1)*n) := by
  have ha : A < 2^n := (show A ≤ n by omega).trans_lt Nat.lt_two_pow_self
  have hh : 2*2^n+1 ≤ 2^(2*n) := calc
    _ ≤ 2^(n+2) := by rw [pow_add]; norm_num; omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc
    _ < 2^n*2^n*(2*2^n+1)^q := by gcongr
    _ ≤ 2^n*2^n*(2^(2*n))^q := by gcongr
    _ = _ := by rw [← pow_mul,← pow_add,← pow_add]; congr 1; ring

include hc hg hS hρ in
theorem eventually_fails (h : ¬ (traceOrbit α (matrixTrace (dyadic ρ))).Finite) :
    ∀ᶠ n in atTop, ¬ Passes ρ α S n := by
  obtain ⟨A,hA⟩ := infinite_orbit_growth ρ α hc hg hS hρ h
  filter_upwards [eventually_ge_atTop (A+2)] with n hn hp
  let m := precision S r n
  have ht : 2^m ≤ A*2^n*possibilities S r (2^n) := calc
    _ ≤ _ := hA m
    _ ≤ A*(2^n*(smallValues ρ α S m (2^n)).ncard) := Nat.mul_le_mul_left _ hp
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (smallValues_bound ρ α hc hg hS _ _)
  exact (rate_bound _ A n hn).not_ge ht

include hS in
theorem eventually_passes (h : (traceOrbit α (matrixTrace (dyadic ρ))).Finite) :
    ∀ᶠ n in atTop, Passes ρ α S n := by
  have hf : (conjugates ρ α).Finite := (finite_matrixOrbit_iff ρ α).mp h
  obtain ⟨H,hH⟩ := identity_small ρ α hS
  filter_upwards [eventually_ge_atTop H,eventually_ge_atTop (conjugates ρ α).ncard] with n hn hk
  let m := precision S r n
  have he : reduction m (dyadicCharacter ρ) ∈ smallValues ρ α S m (2^n) := by
    refine ⟨(hH m).1,fun a ha => ?_⟩
    obtain ⟨t,ht,ht'⟩ := (hH m).2 a ha
    exact ⟨t,ht.trans (by exact_mod_cast hn.trans Nat.lt_two_pow_self.le),ht'⟩
  have ht : (smallValues ρ α S m (2^n)).Finite :=
    (hf.image (reduction m)).subset (fun _ hχ => hχ.1)
  exact ((ncard_image_le hf).trans (hk.trans Nat.lt_two_pow_self.le)).trans
    (Nat.le_mul_of_pos_right _ ((ncard_pos ht).mpr ⟨_,he⟩))

include hc hg hS hρ in
theorem finite_iff_frequently_passes :
    (traceOrbit α (matrixTrace (dyadic ρ))).Finite ↔ ∃ᶠ n in atTop, Passes ρ α S n := by
  refine ⟨fun h => (eventually_passes ρ α hS h).frequently,fun h => ?_⟩
  by_contra hf
  exact h (eventually_fails ρ α hc hg hS hρ hf)

end
end ZilberPink.Trace.ShortWords
