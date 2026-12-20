import ZilberPink.PeriodRank
import ZilberPink.StepFrameSymmetry
import ZilberPink.EllipticModularCharts

/-!
# A positive-period rank-two system is elliptic up to Tate twist
-/

namespace ZilberPink.Coordinates

open Filter Set
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

namespace TateShift

def label (a : Fin r → ℤ) (n : ℤ) := fun i => a i - n

theorem pieces (a : Fin r → ℤ) (n : ℤ) (B : Mat r) (p : ℤ) :
    piece (label a n) B p = piece a B (p+n) := by
  unfold piece
  congr 1
  ext i
  simp [label,sub_eq_iff_eq_add]

theorem steps (a : Fin r → ℤ) (n : ℤ) (B : Mat r) (p : ℤ) :
    step (label a n) B p = step a B (p+n) := by
  unfold step
  congr 1
  ext i
  simp [label,le_sub_iff_add_le]

theorem polarized (n : ℤ) (h : Polarized w a Q B) : Polarized (w-2*n) (label a n) Q B := by
  refine ⟨h.basis,h.nondegenerate,?_,?_,?_,?_⟩
  · intro i j
    rw [zpow_sub₀ (by norm_num : (-1:ℚ) ≠ 0),zpow_mul,show (-1:ℚ)^(2:ℤ) = 1 by norm_num,one_zpow,div_one]
    exact h.parity i j
  · intro p v hv
    rw [pieces] at hv ⊢
    rw [show w-2*n-p+n = w-(p+n) by omega]
    exact h.realForm _ _ hv
  · intro p q v u hv hu he
    rw [pieces] at hv hu
    exact h.orthogonal _ _ _ _ hv hu (by omega)
  intro p v hv hn
  rw [pieces] at hv
  rw [show 2*p-(w-2*n) = 2*(p+n)-w by omega]
  exact h.positive _ _ hv hn

theorem horizontal {d : ℕ} {H F : Vec d → Mat r} (n : ℤ) (h : HorizontalFrame a H F) :
    HorizontalFrame (label a n) H F := by
  refine ⟨h.analytic,h.flags.mono fun _ ht => ⟨ht.1,fun p => by rw [steps,steps,ht.2]⟩,?_⟩
  intro v j
  rw [steps,show label a n j - 1 + n = a j - 1 by unfold label;omega]
  exact h.horizontal v j

end TateShift

namespace Variation

variable {X : Type} [TopologicalSpace X] {d : ℕ} {M : ProjectiveModel X d}

def tateShift (V : Variation M r) (n : ℤ) : Variation M r :=
  { V with
    weight := V.weight-2*n
    label := TateShift.label V.label n
    polarized := fun i x hi => TateShift.polarized n (V.polarized i x hi)
    compatibility := fun i j x hi hj p => by rw [TateShift.pieces,TateShift.pieces,V.compatibility i j x hi hj]
    transversality := fun i k f hf hi => by
      obtain ⟨F,hF⟩ := V.transversality i k f hf hi
      exact ⟨F,TateShift.horizontal n hF⟩ }

variable [IrreducibleSpace X]

theorem period_le_shift (V : Variation M r) (n : ℤ) (Z : Subvariety X) :
    V.data.p Z ≤ (V.tateShift n).data.p Z := by
  apply Int.ofNat_le.mpr
  apply maxRank_mono
  rintro k ⟨i,f,B,hf,hj,hB,hi⟩
  refine ⟨i,f,B,hf,hj,TateShift.horizontal n hB,fun v h => hi v ?_⟩
  intro j
  have he := h j
  change _ ∈ step (TateShift.label V.label n) _ (V.label j - n) at he
  rwa [TateShift.steps,sub_add_cancel] at he

theorem adjacent_of_positive_period (V : Variation M r) {Z : Subvariety X} (hp : 0 < V.data.p Z) :
    ∃ i j, V.label i = V.label j + 1 := by
  by_contra! he
  apply hp.ne'
  suffices maxRank r (V.periodTest Z) = 0 by exact congrArg Int.ofNat this
  classical
  apply Nat.findGreatest_eq_zero_iff.mpr
  rintro k hk _ ⟨i,f,B,_,_,hB,hinj⟩
  have h (j) : step V.label (B 0) (V.label j-1) = step V.label (B 0) (V.label j) := by
    unfold step
    congr 1
    ext t
    have hh := he j t
    change V.label j-1 ≤ V.label t ↔ V.label j ≤ V.label t
    omega
  have hu := hinj (fun _ => 1) (fun j => (h j) ▸ hB.horizontal _ j)
  exact one_ne_zero (congrFun hu ⟨0,hk⟩)

theorem elliptic_shift (V : Variation M 2) {Z : Subvariety X} (hp : 0 < V.data.p Z) :
    ∃ n : ℤ, (V.tateShift n).IsElliptic := by
  obtain ⟨i,j,hij⟩ := V.adjacent_of_positive_period hp
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨s,hs⟩ := JointCusp.StepFrame.complementary V.label (V.polarized x x (V.covers x))
  have h₀ := hs 0
  have h₁ := hs 1
  have cases' (u : Fin 2) : u = 0 ∨ u = 1 := by fin_cases u <;> simp
  have hw : V.weight = V.label 0 + V.label 1 := by
    rcases cases' (s 0) with h|h <;> rcases cases' (s 1) with g|g <;> rw [h] at h₀ <;> rw [g] at h₁ <;> omega
  have hl : V.label 0 = V.label 1 + 1 ∨ V.label 1 = V.label 0 + 1 := by
    rcases cases' i with rfl|rfl <;> rcases cases' j with rfl|rfl <;> omega
  rcases hl with h|h
  · refine ⟨V.label 1,?_,Equiv.refl _,?_⟩
    · change V.weight-2*V.label 1 = 1
      omega
    funext t
    fin_cases t <;> simp [tateShift,TateShift.label,UpperCharts.label,h]
  refine ⟨V.label 0,?_,Equiv.swap 0 1,?_⟩
  · change V.weight-2*V.label 0 = 1
    omega
  funext t
  fin_cases t <;> simp [tateShift,TateShift.label,UpperCharts.label,h]

end Variation
end
end ZilberPink.Coordinates
