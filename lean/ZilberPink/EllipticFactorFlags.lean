import ZilberPink.EllipticFactorPower
import ZilberPink.LegendreLocalRank

/-!
# Recovering elliptic parameters from nearby flags
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine HodgeSum Filter
open scoped Topology
noncomputable section

variable {I X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem parameter_near (A : Parameter M) (x : X) :
    M.Near x (fun y => y ∈ A.variation.flagFiber x x → A.f y = A.f x) := by
  let i := A.sheet x
  have hi : A.f x ∈ i.region := A.charts.covers x
  have hl := (i.analytic_value hi).hasStrictDerivAt.eventually_left_inverse (i.deriv_value_ne hi)
  refine (A.near hl).mono fun y hy he => ?_
  have h : ![i.value (A.f x),1] ∈ step A.variation.label (A.variation.H x x) 1 :=
    (A.charts.step_variation x x _).mpr (by change i.value (A.f x) = i.value (A.f x) * 1; simp)
  rw [he.2 1] at h
  have hh := (A.charts.step_variation x y _).mp h
  change i.value (A.f x) = i.value (A.f y) * 1 at hh
  rw [mul_one] at hh
  exact hy.symm.trans (hh ▸ hl.self_of_nhds)

theorem plus_flag {w : ℤ} {V W : WeightedVariation M w} {x y : X} (h : y ∈ (V.plus W).V.flagFiber x x) :
    y ∈ V.V.flagFiber x x ∧ y ∈ W.V.flagFiber x x := by
  have he (p : ℤ) (v : Vec V.r) (u : Vec W.r) :
      v ∈ step V.V.label (V.V.H x x) p ∧ u ∈ step W.V.label (W.V.H x x) p ↔
      v ∈ step V.V.label (V.V.H x y) p ∧ u ∈ step W.V.label (W.V.H x y) p := by
    have ht : step (Fin.append V.V.label W.V.label) (block (V.V.H x x) (W.V.H x x)) p =
        step (Fin.append V.V.label W.V.label) (block (V.V.H x y) (W.V.H x y)) p := h.2 p
    simpa only [mem_step,left_append,right_append] using Set.ext_iff.mp ht (Fin.append v u)
  have hz (U : WeightedVariation M w) (t : X) (p : ℤ) : (0 : Vec U.r) ∈ step U.V.label (U.V.H x t) p :=
    ⟨0,fun _ _ => rfl,Matrix.mulVec_zero _⟩
  refine ⟨⟨h.1.1,fun p => Set.ext fun v => ?_⟩,⟨h.1.2,fun p => Set.ext fun u => ?_⟩⟩
  · simpa only [hz,and_true] using he p v 0
  simpa only [hz,true_and] using he p 0 u

theorem sum_flag {w : ℤ} {V : WeightedVariation M w} {L : List (WeightedVariation M w)} {x y : X}
    (hV : V ∈ L) (h : y ∈ (WeightedVariation.sum L).V.flagFiber x x) : y ∈ V.V.flagFiber x x := by
  induction L with
  | nil => simp at hV
  | cons W L ih =>
    obtain ⟨hW,hs⟩ := plus_flag (V := W) (W := WeightedVariation.sum L) h
    rcases List.mem_cons.mp hV with rfl | hV
    · exact hW
    exact ih hV hs

def Separates (W : WeightedVariation M 1) (u : X → I → ℂ) : Prop :=
  ∀ x, M.Near x (fun y => y ∈ W.V.flagFiber x x → u y = u x)

theorem separates_pair (A B : Parameter M) : Separates (pair A B) (fun x => ![A.f x,B.f x]) := by
  intro x
  refine ((parameter_near A x).and (parameter_near B x)).mono fun y hy he => ?_
  obtain ⟨h₁,h₂⟩ := plus_flag (V := elliptic A.charts) (W := elliptic B.charts) he
  exact congrArg₂ (fun a b : ℂ => ![a,b]) (hy.1 h₁) (hy.2 h₂)

theorem Separates.power (D B : ModelObj) {W : WeightedVariation B.M 1} {u : B.X → I → ℂ}
    (h : Separates W u) (k : ℕ) : Separates (D.joint B W k) (external D B u k) := by
  intro x
  let S := D.power B k
  apply (S.M.eventually_point_iff x (fun y => S.M.value y ∈ (D.joint B W k).V.flagFiber x x →
    external D B u k (S.M.value y) = external D B u k x)).mp
  have hn (j : Fin k) := (D.slot_regular B k j).preimage_near (h (D.slot B k j x))
  have hz (j : Fin k) : ∀ᶠ y in 𝓝 (S.M.point x), S.M.value y ∈ (D.joint B W k).V.flagFiber x x →
      u (D.slot B k j (S.M.value y)) = u (D.slot B k j x) := by
    apply (S.M.eventually_point_iff x _).mpr
    refine (hn j).mono fun y hy he => hy ?_
    exact sum_flag (V := WeightedVariation.pullback (D.slot_regular B k j) W) (L := D.slotList B W k)
      (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩) he
  filter_upwards [eventually_all.mpr hz] with y hy he
  exact funext fun j => congrFun (hy j.1 he) j.2

end
end ZilberPink.Legendre.Factors
