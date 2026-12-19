import ZilberPink.GOTransport
import ZilberPink.MHIndex
import ZilberPink.ReferenceLattice

/-!
# Monodromy on a finite topological covering

Lift loops at the image of the reference point. Two resulting
transport matrices with the same lift endpoint differ by
upstairs monodromy. Only the reference fiber needs to be
finite for the index bound.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m r : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}
    (V : Variation M r) (hf : N.RegularInCharts M f) (hc : IsCoveringMap hf.onPoints)

private theorem transportChange_congr_target {a b c : M.Points} (he : b = c)
    (γ : Path a b) (δ : Path a c) (h : ∀ t, γ t = δ t) : V.transportChange γ = V.transportChange δ := by
  subst c
  rw [Path.ext (funext h)]

include hc in
theorem exists_pullback_lift_transport {z : T} {x : X} (γ : Path (M.point (f z)) (M.point x)) :
    ∃ y ∈ f ⁻¹' {x}, ∃ δ : Path (N.point z) (N.point y), (V.pullback hf).transportChange δ = V.transportChange γ := by
  let g := hc.liftPath γ (N.point z) γ.source
  let y := N.value (g 1)
  have he (t) : hf.onPoints (g t) = γ t := congrFun (hc.liftPath_lifts γ (N.point z) γ.source) t
  have hy : M.point (f y) = M.point x := (he 1).trans γ.target
  let δ : Path (N.point z) (N.point y) := ⟨g, hc.liftPath_zero γ (N.point z) γ.source, rfl⟩
  refine ⟨y, congrArg M.value hy, δ, ?_⟩
  rw [V.pullback_transportChange hf δ]
  exact V.transportChange_congr_target hy _ γ he

include hc in
theorem pullback_monodromy_relIndex_le (z : T) (h : (f ⁻¹' {f z}).Finite) :
    ((V.pullback hf).monodromyGroup z).relIndex (V.monodromyGroup (f z)) ≠ 0 ∧
      ((V.pullback hf).monodromyGroup z).relIndex (V.monodromyGroup (f z)) ≤ (f ⁻¹' {f z}).ncard := by
  classical
  let W := V.pullback hf
  let Γ := V.monodromyGroup (f z)
  let Δ := (W.monodromyGroup z).subgroupOf Γ
  let S := f ⁻¹' {f z}
  letI : Finite S := h.to_subtype
  have he (q : Γ ⧸ Δ) : ∃ y : S, ∃ γ : Path (N.point z) (N.point y.val), W.transportChange γ = q.out.val := by
    obtain ⟨η, he⟩ := q.out.property
    obtain ⟨y, hy, γ, hγ⟩ := V.exists_pullback_lift_transport hf hc η
    exact ⟨⟨y, hy⟩, γ, hγ.trans he⟩
  choose g γ hγ using he
  have hm {u v : S} (he : u = v) (α : Path (N.point z) (N.point u.val)) (β : Path (N.point z) (N.point v.val)) :
      (W.transportChange α)⁻¹ * W.transportChange β ∈ W.monodromyGroup z := by
    subst v
    exact ⟨β.trans α.symm, by rw [W.transportChange_trans_mul, W.transportChange_symm]⟩
  have hi : Function.Injective g := by
    intro u v huv
    have hh := hm huv (γ u) (γ v)
    rw [hγ, hγ] at hh
    have hd : u.out⁻¹ * v.out ∈ Δ := hh
    exact (Quotient.out_eq u).symm.trans ((QuotientGroup.eq.mpr hd).trans (Quotient.out_eq v))
  exact ⟨Subgroup.index_ne_zero_iff_finite.mpr (Finite.of_injective g hi), Nat.card_le_card_of_injective g hi⟩

include hc in
theorem pullback_monodromy_relIndex (h : ∀ x, (f ⁻¹' {x}).Finite) (z : T) :
    ((V.pullback hf).monodromyGroup z).relIndex (V.monodromyGroup (f z)) ≠ 0 :=
  (V.pullback_monodromy_relIndex_le hf hc z (h _)).1

include hc in
theorem pullback_monodromy_lie (h : ∀ x, (f ⁻¹' {x}).Finite) (z : T) :
    lieSpace ((V.pullback hf).rational_algebraicMonodromy z) = lieSpace (V.rational_algebraicMonodromy (f z)) :=
  SetLike.coe_injective (lie_matrixClosure_eq (V.pullback_monodromyGroup_le hf z)
    (V.pullback_monodromy_relIndex hf hc h z))

end ZilberPink.Coordinates.Variation
