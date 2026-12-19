import ZilberPink.PointSheetUniform

/-!
# Uniform exponents for simultaneous estimates at two scales
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

theorem uniform_double_exponent (P Q : Subvariety X → ℕ → ℕ → X → Prop)
    (hm : ∀ Z k a b x, a ≤ b → P Z k a x → P Z k b x)
    (hn : ∀ Z k a b x, a ≤ b → Q Z k a x → Q Z k b x)
    (h : ∀ (L : Ultrafilter ℕ) (u v k l : ℕ → ℕ) (Z : ℕ → Subvariety X),
      Tendsto u (L : Filter ℕ) atTop → (∀ a, u a ≤ v a) → Subpower L k u → Subpower L l v →
      (∀ a, Z a ∈ M.chartBounded (k a)) →
      ∃ C D : ℕ, ∀ᶠ a in (L : Filter ℕ), ∃ x, P (Z a) (k a) (u a ^ C) x ∧ Q (Z a) (l a) (v a ^ D) x) :
    ∃ c : ℕ, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ M.chartBounded k, ∀ l ≥ k,
      ∃ x, P Y k (k^c) x ∧ Q Y l (l^c) x := by
  classical
  by_contra hf
  have he (a : ℕ) : ∃ (k l : ℕ) (Y : Subvariety X), a+2 ≤ k ∧ k ≤ l ∧ Y ∈ M.chartBounded k ∧
      ¬∃ x, P Y k (k^((a+2)^2)) x ∧ Q Y l (l^((a+2)^2)) x := by
    have hv := not_eventually.mp (not_exists.mp hf ((a+2)^2))
    obtain ⟨k,hk,ha⟩ := (hv.and_eventually (eventually_ge_atTop (a+2))).exists
    obtain ⟨Y,hh⟩ := not_forall.mp hk
    obtain ⟨hY,hh⟩ := Classical.not_imp.mp hh
    obtain ⟨l,hh⟩ := not_forall.mp hh
    obtain ⟨hl,hh⟩ := Classical.not_imp.mp hh
    exact ⟨k,l,Y,ha,hl,hY,hh⟩
  choose k l Y hk hl hY hn' using he
  let L : Ultrafilter ℕ := Ultrafilter.of atTop
  have hL : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let w := fun (m : ℕ → ℕ) (a : ℕ) => m a ^ (a+2)
  have hs (m : ℕ → ℕ) (hm : ∀ a, k a ≤ m a) : Subpower L m (w m) := by
    intro d
    filter_upwards [(eventually_ge_atTop d).filter_mono hL] with a ha
    have h₁ := (hk a).trans (hm a)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hsk := hs k (fun _ => le_rfl)
  have hu : Tendsto (w k) (L : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(eventually_ge_atTop b).filter_mono hL,hsk 1] with a ha hb
    rw [pow_one] at hb
    exact ha.trans ((Nat.le_add_right a 2).trans ((hk a).trans hb))
  obtain ⟨C,D,h⟩ := h L (w k) (w l) k l Y hu (fun a => Nat.pow_le_pow_left (hl a) _) hsk (hs l hl) hY
  obtain ⟨a,⟨x,hx,hy⟩,ha⟩ := (h.and ((eventually_ge_atTop (max C D)).filter_mono hL)).exists
  have hpow (m : ℕ → ℕ) (e : ℕ) (he : e ≤ a) (hm : k a ≤ m a) :
      w m a ^ e ≤ m a ^ ((a+2)^2) := by
    have hk' := hk a
    unfold w
    rw [← pow_mul,pow_two]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
  exact hn' a ⟨x,hm _ _ _ _ _ (hpow k C ((le_max_left _ _).trans ha) le_rfl) hx,
    hn _ _ _ _ _ (hpow l D ((le_max_right _ _).trans ha) (hl a)) hy⟩

variable {M}

theorem SeparatedTests.relax {Y : Subvariety X} {k l : ℕ} {A B : ℝ} {x : X}
    (h : M.SeparatedTests Y l A x) (hk : k ≤ l) (hA : A ≤ B) : M.SeparatedTests Y k B x :=
  ⟨h.1,fun j hj p hp hn => (Real.exp_le_exp.mpr (neg_le_neg hA)).trans (h.2 j hj p (tests_mono _ hk hp) hn)⟩

end
end ZilberPink.Coordinates.ProjectiveModel
