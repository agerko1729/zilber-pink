import ZilberPink.LowFamilyLifting
import ZilberPink.LowFamilyLift
import ZilberPink.LowFamilySection

/-!
# Geometric monodromy and local Hodge extension on the prescribed parameter space
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open BoundaryFamily Equations.Filtered AffineLine
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {b c d : (D.sheets (Mat r)).Total} {S : Set (Path (D.X b.proj).w (D.X b.proj).w)}

variable {L : Mat r}

open Configuration Equations.Filtered.Exceptional
variable {k n l : ℕ}

variable {T : ModelObj} (F : Family T.M.Points q) {j : Fin T.n} {s : Fin q → Fin T.n}

/-- One exceptional set works simultaneously for all ranks
and all choices of integral variation. The integral marking
of the group extension may differ from that in the local
family. Gluing the Hodge filtrations globally is not asserted. -/
theorem geometric_family (ht : T.M.StableOverAlgebraics) (hj : ∀ z, T.M.rep z j ≠ 0)
    (hp : ∀ z, deleted s (T.M.chart j z) = (F.X (T.M.point z)).P)
    (hm : F.stationary) (hx : F.arithmeticMark) :
    ∃ A : Set T.M.Points, IsMeagre A ∧ Dense Aᶜ ∧ ((Order.height (whole T.X)).toNat ≤ 1 → A.Countable) ∧
      ∀ y ∉ A, ∃ E : Patch (fun z => (F.X z).P) y (Order.height (whole T.X)).toNat T.n q,
        E.s = s ∧ (∀ t, E.D.g t = T.M.chart j (T.M.value (E.f t))) ∧
        ∀ (r : ℕ) (V : Variation (model (F.X y).P) r), F.FiniteHodgeOrbit y V ∧
          ∃ M : V.MonodromySplit (smooth _) (ClosedFamily.mark (F.X y).w),
            Nonempty (F.VerticalLift y V M) ∧
            ExtendsLocally M.moving.variation (F.X y).w (deleted s ∘ E.D.g) E.b := by
  obtain ⟨h₁,h₂⟩ := exceptional_meagre ht hj
  refine ⟨exceptionalParameters T j,h₁,h₂,exceptional_countable hj,?_⟩
  intro y hy
  obtain ⟨E,hE,hS,hg⟩ := model_patch ht T.smooth.2 hj (P := fun z => (F.X z).P) hp (T.M.value y)
  refine ⟨E,hS,hg,fun r V => ?_⟩
  have h := F.finite_hodge_on_model ht hj hp hm hx hy V
  obtain ⟨M⟩ := V.exists_monodromySplit_smooth (smooth _) (ClosedFamily.mark (F.X y).w)
  refine ⟨h,M,(F.finite_iff_verticalLift y V M).mp h,?_⟩
  exact moving_total_off_low E.D (hx y) E.member (by rw [hE];exact hp _) (by rw [hE];exact hy) M

end Family
end
end ZilberPink.Energy.Characters
