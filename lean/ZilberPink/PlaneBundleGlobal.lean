import ZilberPink.PlaneBundleFinite
import ZilberPink.PlaneBundleRepair

/-!
# A global basis from interpolation in a single fiber

Start with sections spanning one fiber and remove the
finitely many determinant zeros. Every correction preserves
holomorphy in the plane and meromorphy at infinity.
-/

namespace ZilberPink.Coordinates.PlaneBundle.Atlas

open Function Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {A : Atlas r} {F : ℂ → Mat r}

theorem RegularMatrix.repair (h : A.RegularMatrix F) (hu : ∃ t, (F t).det ≠ 0) (z : ℂ) :
    ∃ G : ℂ → Mat r, A.RegularMatrix G ∧ (G z).det ≠ 0 ∧ ∀ t, (F t).det ≠ 0 → (G t).det ≠ 0 := by
  obtain ⟨i,hi⟩ := A.covers z
  have ht : ¬ ∀ᶠ t in 𝓝 z, A.localDet F i t = 0 := by
    intro hh
    obtain ⟨t,h₁,h₂,h₃⟩ := ((h.isolated hu z).and
      ((hh.and ((A.opened i).mem_nhds hi)).filter_mono nhdsWithin_le_nhds)).exists
    exact (A.localDet_ne_iff F h₃).mpr h₁ h₂
  obtain ⟨n,b,hb,hn,he⟩ := (h.det hi).exists_eventuallyEq_pow_smul_nonzero_iff.mpr ht
  exact remove_zero hi n h hb hn he

private theorem correct (S : Finset ℂ) (h : A.RegularMatrix F) (hu : ∃ t, (F t).det ≠ 0)
    (hs : ∀ t, (F t).det = 0 → t ∈ S) : Nonempty A.Frame := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty => exact ⟨h.frame fun t ht => Finset.notMem_empty t (hs t ht)⟩
  | @insert z S _ ih =>
    obtain ⟨G,hG,hz,h'⟩ := h.repair hu z
    refine ih hG ⟨z,hz⟩ fun t ht => ?_
    rcases Finset.mem_insert.mp (hs t (not_ne_iff.mp fun h => h' t h ht)) with he | he
    · exact (hz (he ▸ ht)).elim
    exact he

theorem RegularMatrix.exists_frame (h : A.RegularMatrix F) (hu : ∃ t, (F t).det ≠ 0) : Nonempty A.Frame := by
  have hf := h.finite_zeros hu
  exact correct hf.toFinset h hu fun _ ht => hf.mem_toFinset.mpr ht

variable (A)

theorem frame_of_spanning_sections {x : ℂ}
    (h : ∀ v : Vec r, ∃ s : ℂ → Vec r, s x = v ∧ A.Holomorphic s ∧ A.PolynomialGrowth s) :
    Nonempty A.Frame := by
  choose s he hh hg using h
  let F : ℂ → Mat r := fun t i j => s (fun k => (1 : Mat r) k j) t i
  have hF : A.RegularMatrix F := fun j => A.regularSection_of_growth (hh _) (hg _)
  have hx : F x = 1 := by
    ext i j
    exact congrFun (he (fun k => (1 : Mat r) k j)) i
  exact hF.exists_frame ⟨x,by rw [hx,Matrix.det_one]; exact one_ne_zero⟩

theorem frame_of_interpolation
    (h : ∀ (x : ℂ) (v : Vec r), ∃ s : ℂ → Vec r, s x = v ∧ A.Holomorphic s ∧ A.PolynomialGrowth s) :
    Nonempty A.Frame :=
  A.frame_of_spanning_sections (h 0)

end
end ZilberPink.Coordinates.PlaneBundle.Atlas
