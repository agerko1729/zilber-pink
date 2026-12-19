import ZilberPink.AffineLoopInput
import ZilberPink.AffineLoopChoose
import ZilberPink.AffineLoopExtend

/-!
# Dominant constructible realization of finite covering kernels

Induct on the dimension of the principal open. The induction
hypothesis controls the section. Ordered solutions at the section
give a second covering with trivial horizontal action. One
vertical comparison suffices for all loops in the chosen family.
-/

namespace ZilberPink.PathCover

open Set Function Coordinates RiemannCover.Moments AffineTest
noncomputable section

variable {k : ℕ} {p : PrimeChart.Pol (k+1)} (L : LineRegion p)
    {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] {π : Ω → PolyRegion p} (hπ : IsCoveringMap π)

omit [T2Space Ω] in
private theorem lift_order {d n m : ℕ} (H : LoopKiller (Restriction.proj (π := π) L.embedding_horizontal))
    {T : Set (Slots H.I d n m → ℂ)} (hT : T ⊆ Slots.locus p H.S H.f L.family.w d n m)
    (ht : Test T) (hc : IsPathConnected T) (hl : ¬ IsMeagre ((fun x => x ∘ Slots.prev ∘ H.f) '' T))
    (y : H.S) (a : Base d n m (L.family.P (H.proj y))) (w : Rows d n ℂ)
    (ha : Matches hπ (L.vertical (H.proj y)) (L.family.zero (H.proj y)) a)
    (hw : Slots.data y.val a.val L.family.w w ∈ T) : Nonempty (LoopKiller π) := by
  let g : C(T,H.S) := coordinateMap Slots.prev (fun _ ht => (hT ht).1)
  let u := H.proj.comp g
  let v : C(T,Rows d n ℂ) := ⟨fun t i j => t.val (Slots.rows i j),continuous_pi fun i =>
    continuous_pi fun j => (continuous_apply (Slots.rows i j)).comp continuous_subtype_val⟩
  have hg (s : T) : s.val ∘ Slots.coeff ∈ Good d (L.family.P (u s)) :=
    by
      intro t hs
      have hh := (L.mem (u s) t).mp hs
      change MvPolynomial.eval (Fin.cons t (s.val ∘ Slots.prev ∘ H.f)) p ≠ 0 at hh
      exact (hT s.property).2.1 t hh
  have hv (s : T) : Presents (s.val ∘ Slots.coeff) L.family.w (v s) := by
    rw [← (hT s.property).2.2.1]
    exact (hT s.property).2.2.2
  let x : T := ⟨Slots.data y.val a.val L.family.w w,hw⟩
  refine L.extend hπ ht hc (Slots.prev ∘ H.f) Slots.coeff v hl u (fun _ => rfl) hg hv x ?_ ha
  intro β
  exact Restriction.returns hπ L.embedding_horizontal (β.map u.continuous)
    (H.returns (Restriction.covering hπ L.embedding_horizontal) (β.map g.continuous))

include hπ in
theorem LineRegion.loopKiller (hfin : ∀ y, (π ⁻¹' {y}).Finite)
    (H : LoopKiller (Restriction.proj (π := π) L.embedding_horizontal)) : Nonempty (LoopKiller π) := by
  obtain ⟨d,n,m,T,hT,ht,hc,hl,y,a,w,ha,hw⟩ := L.select hπ H hfin
  exact lift_order L hπ H hT ht hc hl y a w ha hw

theorem exists_loopKiller (n : ℕ) {q : PrimeChart.Pol n} (hq : q ≠ 0)
    {σ : Ω → PolyRegion q} (hc : IsCoveringMap σ) (hf : ∀ y, (σ ⁻¹' {y}).Finite) :
    Nonempty (LoopKiller σ) := by
  induction n generalizing Ω with
  | zero => exact loopKiller_zero hq hc
  | succ n ih =>
    obtain ⟨L⟩ := exists_lineRegion hq
    obtain ⟨H⟩ := ih L.nonzero (Restriction.covering hc L.embedding_horizontal)
      (Restriction.finite L.embedding_horizontal hf)
    exact L.loopKiller hc hf H

end
end ZilberPink.PathCover

namespace ZilberPink.Coordinates

theorem affineLoopRealization : AffineLoopRealization := by
  intro n p hp Ω _ _ π hc hf
  obtain ⟨H⟩ := PathCover.exists_loopKiller n hp hc hf
  exact H.recode

end ZilberPink.Coordinates
