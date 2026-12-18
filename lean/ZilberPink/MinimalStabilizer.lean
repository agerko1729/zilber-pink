import ZilberPink.FlagStabilizer

/-!
# Local separation on a subset of the polarized quotient

Among lifted points in any open set, choose one with smallest
flag stabilizer. Near that point every stabilizer on the lifted
subset equals the central stabilizer. Identifications nearby
then preserve each step of the flag.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)}

def LocallySeparated (A : Set (PolarizedQuotient w a Q Γ)) (C : polarizedFrames w a Q) : Prop :=
  ∀ᶠ t in 𝓝 (C, C), mk Γ t.1 ∈ A → mk Γ t.1 = mk Γ t.2 →
    ∀ p, step a t.1.val p = step a t.2.val p

variable {A : Set (PolarizedQuotient w a Q Γ)}
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
  (hI : ∀ e ∈ Γ, e.integral)

include hQ hI in
theorem eventually_flagStabilizer_le (C : polarizedFrames w a Q) :
    ∀ᶠ B in 𝓝 C, flagStabilizer Γ B ≤ flagStabilizer Γ C := by
  have hc : Continuous (fun B : polarizedFrames w a Q => (B.val, B.val)) :=
    continuous_subtype_val.prodMk continuous_subtype_val
  filter_upwards [(hc.tendsto C).eventually
    (eventually_integralFlagTransports_subset C.property C.property)] with B hb e he
  have hm : e ∈ integralFlagTransports a Q Q C.val C.val :=
    hb B.property B.property ⟨hI e he.1, hQ e he.1, he.2⟩
  exact ⟨he.1, hm.2.2⟩

include hQ hI in
theorem locallySeparated_of_min {C : polarizedFrames w a Q}
    (hmin : ∀ᶠ B in 𝓝 C, mk Γ B ∈ A → Nat.card (flagStabilizer Γ C) ≤ Nat.card (flagStabilizer Γ B)) :
    LocallySeparated A C := by
  have hc : (flagStabilizer Γ C : Set (RationalChange r)).Finite := by
    exact (finite_integralFlagStabilizer C.property).subset fun e he => ⟨hI e he.1, hQ e he.1, he.2⟩
  have ht : ∀ᶠ B in 𝓝 C, mk Γ B ∈ A → flagStabilizer Γ C ≤ flagStabilizer Γ B := by
    filter_upwards [hmin, eventually_flagStabilizer_le hQ hI C] with B hm hb hB
    exact (eq_of_subset_of_ncard_le hb (hm hB) hc).ge
  filter_upwards [(continuous_fst.tendsto (C, C)).eventually ht,
    eventually_mk_eq_iff_stabilizer hQ hI C] with t ht he hm heq p
  obtain ⟨e, hf⟩ := he.mp heq
  exact ((ht hm e.property).2 p).symm.trans (hf p).symm

def SeparatedOn (A : Set (PolarizedQuotient w a Q Γ)) (U : Set (Mat r)) : Prop :=
  ∀ B D : polarizedFrames w a Q, B.val ∈ U → D.val ∈ U →
    mk Γ B ∈ A → mk Γ B = mk Γ D → ∀ p, step a B.val p = step a D.val p

theorem LocallySeparated.exists_open {C : polarizedFrames w a Q} (h : LocallySeparated A C) :
    ∃ U, IsOpen U ∧ C.val ∈ U ∧ SeparatedOn A U := by
  obtain ⟨P, hP, T, hT, hPT⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨D, hD, hd, hc⟩ := mem_nhds_iff.mp (inter_mem hP hT)
  obtain ⟨U, ho, rfl⟩ := isOpen_induced_iff.mp hd
  exact ⟨U, ho, hc, fun B E hb he => hPT (a := (B, E)) ⟨(hD hb).1, (hD he).2⟩⟩

theorem SeparatedOn.locallySeparated {U : Set (Mat r)} (h : SeparatedOn A U)
    {C : polarizedFrames w a Q} (hU : U ∈ 𝓝 C.val) : LocallySeparated A C := by
  have ht := (continuous_subtype_val.tendsto C).eventually hU
  filter_upwards [(continuous_fst.tendsto (C, C)).eventually ht,
    (continuous_snd.tendsto (C, C)).eventually ht] with t h₁ h₂
  exact h t.1 t.2 h₁ h₂

include hQ hI in
theorem exists_separated_open {W : Set (Mat r)} (ho : IsOpen W)
    (hn : ∃ C : polarizedFrames w a Q, C.val ∈ W ∧ mk Γ C ∈ A) :
    ∃ U ⊆ W, IsOpen U ∧ SeparatedOn A U ∧ ∃ C : polarizedFrames w a Q, C.val ∈ U ∧ mk Γ C ∈ A := by
  classical
  have he : ∃ n, ∃ C : polarizedFrames w a Q,
      C.val ∈ W ∧ mk Γ C ∈ A ∧ Nat.card (flagStabilizer Γ C) = n := by
    obtain ⟨C, hc, hm⟩ := hn
    exact ⟨_, C, hc, hm, rfl⟩
  obtain ⟨C, hc, hm, heq⟩ := Nat.find_spec he
  have hs : LocallySeparated A C := by
    apply locallySeparated_of_min hQ hI
    filter_upwards [(continuous_subtype_val.tendsto C).eventually (ho.mem_nhds hc)] with B hb ha
    rw [heq]
    exact Nat.find_min' he ⟨B, hb, ha, rfl⟩
  obtain ⟨U, hu, hcu, hs⟩ := hs.exists_open
  exact ⟨U ∩ W, inter_subset_right, hu.inter ho, fun B D hb hd => hs B D hb.1 hd.1, C, ⟨hcu, hc⟩, hm⟩

end ZilberPink.Coordinates.PolarizedQuotient
