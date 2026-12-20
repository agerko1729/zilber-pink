import ZilberPink.JointGrowthTest
import ZilberPink.JointGrowthPeriod

/-!
# A joint orbit bound over each dense set

The bound asks for a list of each prescribed length from
the dense set. No height, complexity or field degree enters
the statement. The universal version remains open.
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set AffinePrincipal
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) (S : Set B.X) (hs : S.Nonempty)

def Lists (k : ℤ) : Prop :=
  ∀ n : ℕ, ∃ L : List B.X, L.length = n ∧ (∀ x ∈ L, x ∈ S) ∧ (n:ℤ) * k ≤ size W L

theorem size_nonneg (L : List B.X) : 0 ≤ size W L :=
  Filtered.rank_nonneg _ _

include hs in
theorem slope_iff_lists (k : ℤ) : k ≤ slope W S ↔ Lists W S k := by
  constructor
  · intro hk n
    induction n with
    | zero => exact ⟨[],rfl,by simp,by simpa only [Nat.cast_zero,zero_mul] using size_nonneg W []⟩
    | succ n ih =>
      obtain ⟨L,hl,hL,he⟩ := ih
      obtain ⟨x,hx,hg⟩ := width_attained W S hs L
      refine ⟨x::L,by rw [List.length_cons,hl],List.forall_mem_cons.mpr ⟨hx,hL⟩,?_⟩
      have hu := hk.trans (slope_le_width W S hs L)
      unfold gain at hg
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      omega
  intro h
  by_contra! hk
  obtain ⟨c,hc⟩ := size_le W S hs
  let n := c.toNat + 1
  obtain ⟨L,hl,hL,he⟩ := h n
  have hu := hc L hL
  rw [hl] at hu
  have ht := mul_le_mul_of_nonneg_left (show slope W S + 1 ≤ k by omega) (show 0 ≤ (n:ℤ) from Int.natCast_nonneg _)
  rw [mul_add,mul_one] at ht
  omega

def ComplexLists (f : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), let B := obj p hp
    ∀ W : WeightedVariation B.M 0, PointExcess.HasMonodromyRanks W → 4 ≤ W.r → 0 < d →
    W.V.data.p (whole B.X) = d → ∀ S : Set B.X, Dense S →
      Lists W S (W.V.data.a (whole B.X) - d - f (d + W.r))

theorem analyticZilberPink_iff_lists {f : ℕ → ℕ} (hf : PointExcess.SmallOnRays f) :
    AnalyticZilberPink ↔ ComplexLists f := by
  rw [analyticZilberPink_iff hf]
  constructor
  · intro h d p hp B W hm hr hd he S hS
    have ht := h d p hp W hm hr hd he S hS
    change W.V.data.a (whole B.X) ≤ slope W S + d + f (d + W.r) at ht
    apply (slope_iff_lists W S hS.nonempty _).mp
    omega
  intro h d p hp B W hm hr hd he S hS
  have ht := (slope_iff_lists W S hS.nonempty (W.V.data.a (whole B.X) - d - f (d + W.r))).mpr (h d p hp W hm hr hd he S hS)
  omega

theorem analyticZilberPink_iff_linear : AnalyticZilberPink ↔ ComplexLists (fun _ => 0) :=
  analyticZilberPink_iff_lists (PointExcess.smallOnRays_const 0)

end
end ZilberPink.Coordinates.JointGrowth
