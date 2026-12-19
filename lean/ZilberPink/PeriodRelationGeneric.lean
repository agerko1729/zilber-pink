import ZilberPink.PeriodRelationAvoid
import ZilberPink.AAGOpenClosed
import ZilberPink.SPRegular

/-!
# Local agreement along a closed relation persists generically
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open TopologicalSpace Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

theorem generic_of_relation (M : ProjectiveModel X n) (N : ProjectiveModel T m)
    (Y : Subvariety X) {E : Set X} (hE : IsClosed E) {R : Set (M.Product N)}
    (hR : IsClosed R) {Q : M.Product N → Prop}
    (hQ : ∀ t ∈ R, t.fst ∈ (Y : Set X) \ E →
      (M.segre N).Near t (fun u => u ∈ R → u.fst ∈ (Y : Set X) \ E → (Q u ↔ Q t)))
    {x : X} (hx : x ∈ (Y : Set X) \ E)
    (hg : M.Near x (fun y => y ∈ (Y : Set X) \ E → ∀ t ∈ R, t.fst = y → Q t)) :
    ∃ D : Set X, IsClosed D ∧ ¬ (Y : Set X) ⊆ D ∧
      ∀ t ∈ R, t.fst ∈ (Y : Set X) \ D → Q t := by
  have hf := M.regular_fst N
  let U := (Product.fst : M.Product N → X) ⁻¹' Eᶜ
  let A := R ∩ Product.fst ⁻¹' (Y : Set X)
  have ho : IsOpen U := hE.isOpen_compl.preimage hf.continuous
  have ha : IsClosed A := hR.inter (Y.isClosed.preimage hf.continuous)
  let B := (M.segre N).onOpenClosed ho ha
  have hi := ((M.segre N).sameCoordinates_onOpenClosed ho ha).regular
  let bad : Set ↥(U ∩ A) := {t | ¬ Q t.val}
  have hb : IsClosed bad := by
    apply B.isClosed_of_near_iff
    intro t
    have h := hi.preimage_near (y := t) (hQ t.1 t.2.2.1 ⟨t.2.2.2,t.2.1⟩)
    exact h.mono fun u hu => not_congr (hu u.2.2.1 ⟨u.2.2.2,u.2.1⟩)
  obtain ⟨C,hC,hx',hbad⟩ := (hf.comp hi).exists_closed_avoiding hb (hg.mono (by
    rintro y hy ⟨t,ht,rfl⟩
    exact ht (hy ⟨t.2.2.2,t.2.1⟩ t.1 t.2.2.1 rfl)))
  refine ⟨E ∪ C,hE.union hC,fun h => (h hx.1).elim hx.2 hx',fun t ht hh => ?_⟩
  by_contra hn
  exact hh.2 (.inr (hbad ⟨⟨t,fun he => hh.2 (.inl he),ht,hh.1⟩,hn,rfl⟩))

end
end ZilberPink.Coordinates.ProjectiveModel
