import ZilberPink.ScalarOrbitCriterion

/-! Scalar criteria in terms of finite residue readings. -/

namespace ZilberPink.ScalarOrbit

open Set Filter Function Arithmetic Trace
open scoped Topology
noncomputable section

variable {r : ℕ} {G Γ Y : Type} [Group G] [Group Γ] [Group Y] [TopologicalSpace Y]

/-- Residues of traces on ordinary words of the reference group. -/
abbrev Table (Γ G : Type) := (m : ℕ) → Γ → G → ZMod (2^m)

section Readings
variable (T : Table Γ G) (S : Set G) (r : ℕ)

def LiftAt (w : G) (m : ℕ) : Prop :=
  ∀ b, (∀ u ∈ Energy.tests S (2*r^2), T m b u = T m 1 u) → T (m+1) b w = T (m+1) 1 w

def Lifting : Prop := ∀ w ∈ Energy.tests S (2*r^2), ∃ᶠ m in atTop, LiftAt T S r w m

def Sparse : Prop :=
  ∀ w ∈ Energy.tests S (2*r^2), ∀ A : ℕ, ∃ m, A * (range fun b => T m b w).ncard < 2^m

def bound := (4^(Energy.tests S (4*r^2)).ncard).factorial

structure Criteria (F : Prop) (N : ℕ) : Prop where
  lifting : F ↔ Lifting T S r
  sparse : F ↔ Sparse T S r
  size : F → N ≤ bound S r
  growth : ¬F → ∃ w ∈ Energy.tests S (2*r^2), ∃ n, ∀ m, 2^m ≤ 2^n * (range fun b => T m b w).ncard

end Readings

variable (α : Γ →* MulAut Y) (hc : ∀ b, Continuous (α b)) (ρ : Rep Y r)
    (ht : Continuous (traceFn ρ))
local notation "χ" => traceFn ρ
variable (i : G →* Y) (hd : DenseRange i) {S : Set G} (hg : Submonoid.closure S = ⊤)
    (hs : S.Finite)

include hc ht hd hg hs in
theorem criteria (T : Table Γ G) (he : ∀ m b w, T m b w = red m (χ (α b (i w)))) :
    Criteria T S r (traceOrbit α χ).Finite (traceOrbit α χ).ncard := by
  have hq (m w) : (range fun b => T m b w) = readings α ρ (i w) m := by
    simp only [he,readings]
  have hl (w m) : LiftAt T S r w m ↔ Lifts α ρ (i w) m := by
    have hone (y : Y) : α 1 y = y := by rw [map_one];rfl
    simp only [LiftAt,Lifts,he,hone,agrees_iff α hc ρ ht i hd hg]
  constructor
  · simp only [Lifting,hl]
    exact finite_iff_lifts α hc ρ ht i hd hg hs
  · simp only [Sparse,hq]
    exact finite_iff_sparse α hc ρ ht i hd hg hs
  · exact orbit_bound α hc ρ ht i hd hg hs
  · simp only [hq]
    exact infinite_readings α hc ρ ht i hd hg hs

end
end ZilberPink.ScalarOrbit
