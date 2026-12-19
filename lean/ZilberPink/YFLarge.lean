import ZilberPink.YFSample
import ZilberPink.YFBall
import Mathlib.Data.Int.Interval

/-!
# A rank bound for detecting infinite image by an integral trace
-/

namespace ZilberPink.Energy

open Set Arithmetic

def witnessLength (r : ℕ) := (2 * r + 1) ^ (r ^ 2) + r ^ 2

variable {F : Type*} [Group F] {r : ℕ} {S : Set F}
    (ρ : F →* Matrix (Fin r) (Fin r) ℂ) (χ : F → ℤ)

theorem large_short_trace (hs : S.Finite) (hg : Submonoid.closure S = ⊤)
    (hi : (range ρ).Infinite) (ht : TraceSeparates ρ) (hc : ∀ a, (ρ a).trace = (χ a : ℂ)) :
    ∃ a ∈ tests S (witnessLength r), (r : ℤ) < |χ a| := by
  classical
  by_contra! h
  obtain ⟨d, u, hd, hu, hsep⟩ := separating_tests ρ hg ht
  let n := (2 * r + 1) ^ (r ^ 2)
  let I := Finset.Icc (-(r : ℤ)) (r : ℤ)
  have hi' : I.card = 2 * r + 1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  let f := fun (A : Matrix (Fin r) (Fin r) ℂ) i => (A * ρ (u i)).trace
  let g := fun (v : Fin d → ↥I) i => ((v i).val : ℂ)
  have hm : MapsTo f (ρ '' tests S n) (range g) := by
    rintro _ ⟨a, ha, rfl⟩
    have hk (i : Fin d) : χ (a * u i) ∈ I :=
      Finset.mem_Icc.mpr (abs_le.mp (h _ (tests_mul ha (hu i))))
    refine ⟨fun i => ⟨χ (a * u i), hk i⟩, funext fun i => ?_⟩
    exact (hc _).symm.trans (congrArg Matrix.trace (map_mul ρ _ _))
  have hin : InjOn f (ρ '' tests S n) := hsep.mono (image_subset_range ..)
  have hh := ncard_le_ncard_of_injOn f hm hin (finite_range g)
  have hb : (range g).ncard ≤ n := calc
    _ ≤ (univ : Set (Fin d → ↥I)).ncard := by rw [← image_univ]; exact ncard_image_le
    _ = (2 * r + 1) ^ d := by simp [hi']
    _ ≤ n := Nat.pow_le_pow_right (by omega) hd
  exact (image_tests_growth ρ hs hg hi n).not_ge (hh.trans hb)

end ZilberPink.Energy
