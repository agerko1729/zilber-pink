import ZilberPink.BranchGraph
import ZilberPink.BranchPairs
import ZilberPink.BranchRegular
import ZilberPink.BranchThin
import ZilberPink.PeriodRelationGeneric

/-! # Algebraicity of the singular preimage from Jacobian orders and the fiber relation -/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n d r k l p e : ℕ}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y d}
    {u v : DomainQuotient Γ D} {x : X} {y : Y}

namespace BranchMap

variable [IrreducibleSpace X] [IrreducibleSpace Y] (P : BranchMap M Γ D p) (S : BranchMap N Γ D p)

theorem isClosed_irregular [T2Space (DomainQuotient Γ D)] (hs : M.Smooth) (ht : N.Smooth)
    (hP : range P.map ⊆ range S.map) (hS : CompactLifts S.map)
    (hR : IsClosed {t : M.Product N | P.val t.fst = S.val t.snd})
    (hz : ∀ (x : X) (k : ℕ) (L : EmbeddingChart (P.val x) k),
      ComplexGerms.ZerosAt (L.coord '' (range S.map ∩ L.region)) (P.coord L x))
    (ho : ∀ x, Regular (range S.map) (P.val x) p → M.Near x (fun y => Regular (range S.map) (P.val y) p))
    (hg : P.GenericOrders) : IsClosed {x | ¬ Regular (range S.map) (P.val x) p} := by
  classical
  apply M.isClosed_of_generic_avoidance
  intro Z hn
  obtain ⟨x,hx,hr⟩ := not_subset.mp hn
  have hr' := ho x (not_not.mp hr)
  obtain ⟨m,E,hE,hne,hord⟩ := hg Z
  have hcl : M.point x ∈ closure (M.value ⁻¹' ((Z : Set X) \ E)) := by rw [M.closure_diff hE hne];exact hx
  have hnear : ∀ᶠ y in 𝓝 (M.point x), Regular (range S.map) (P.val (M.value y)) p :=
    (M.eventually_point_iff x _).mpr hr'
  obtain ⟨v,hv,hvr⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually hnear).exists
  have aux (x) (h : Regular (range S.map) (P.val x) p) :
      P.HasGraph x ∧ ∀ y, P.val x = S.val y → P.Supports S x y := by
    obtain ⟨A⟩ := hs.2.exists_local_plot x
    exact P.regular_supports S A hP Subset.rfl h
  have hh := P.graph_on_diff hs hE hord hv (aux _ hvr).1
  obtain ⟨F,hF,hnf,hf⟩ := M.generic_of_relation N Z hE hR (Q := fun t => P.Supports S t.fst t.snd)
    (fun t ht' hy => (P.near_supports_iff S hs ht ht' (hh _ hy)).mono fun _ h h' _ => h h')
    (x := M.value v) hv ((ho _ hvr).mono (by rintro a ha _ t ht' rfl;exact (aux _ ha).2 _ ht'))
  refine ⟨E ∪ F,hE.union hF,fun h => (isPreirreducible_iff_isClosed_union_isClosed.mp Z.isIrreducible.2 E F hE hF h).elim hne hnf,?_⟩
  intro t ht'
  by_contra! hn'
  obtain ⟨A⟩ := hs.2.exists_local_plot t
  obtain ⟨_,⟨L⟩⟩ := P.charts (P.val t)
  exact ht'.2 (P.regular_of_supports S A L hP hS (hz _ _ L) (hh _ ⟨ht'.1,fun h => hn' (.inl h)⟩)
    (fun y hy => hf ⟨t,y⟩ hy ⟨ht'.1,fun h => hn' (.inr h)⟩))

end BranchMap
end ZilberPink.Coordinates.DomainQuotient
