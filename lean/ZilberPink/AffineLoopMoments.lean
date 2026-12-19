import ZilberPink.AffineLoopReturns
import ZilberPink.RiemannMomentPresentation

/-!
# Triviality of loop actions when all moment rows are ordered
-/

namespace ZilberPink.RiemannCover.Moments

open Set Function PathCover Topology Path.Homotopic.Quotient Coordinates
noncomputable section

variable {Y Ω : Type} [TopologicalSpace Y] [TopologicalSpace Ω] [T2Space Y]
  {d n m : ℕ} (L : Family Y d n m) {P : Finset ℂ} {y : Y}

theorem Family.returns_of_rows (γ : Path y y) (v : unitInterval → Rows d n ℂ)
    (hc : Continuous v) (he : v 1 = v 0) (h : ∀ t, Presents (L.u (γ t)).1 (L.u (γ t)).2 (v t)) :
    Returns L.cover (Path.Homotopic.Quotient.mk γ) := by
  intro u
  have hp : L.proj u.val = y := u.property
  have hu : Satisfies (L.u (γ 0)).1 (L.u (γ 0)).2 (L.v u.val) := by
    rw [γ.source.trans hp.symm]
    exact u.val.property
  obtain ⟨j,hj⟩ := ((h 0).satisfies_iff _).mp hu
  let T : C(unitInterval,L.Total) :=
    ⟨fun t => ⟨(γ t,v t j),(h t).satisfies j⟩,(γ.continuous.prodMk ((continuous_apply j).comp hc)).subtype_mk _⟩
  have hT : T 0 = u.val := Subtype.ext (Prod.ext (γ.source.trans hp.symm) hj)
  have hh : T = L.cover.liftPath γ u.val (γ.source.trans hp.symm) := (L.cover.eq_liftPath_iff' _).mpr ⟨rfl,hT⟩
  apply Subtype.ext
  change L.cover.liftPath γ u.val _ 1 = u.val
  rw [← hh]
  exact Subtype.ext (Prod.ext (γ.target.trans hp.symm) ((congrFun he j).trans hj))

theorem Family.returns_plane (a : Base d n m P) (f : C(punctured P,Y))
    (hf : ∀ t, L.u (f t) = (a.val,t.val)) {b : punctured P} (γ : Path b b)
    (h : Returns L.cover (Path.Homotopic.Quotient.mk (γ.map f.continuous))) : Returns (plane a).cover (Path.Homotopic.Quotient.mk γ) := by
  apply (returns_iff _ _).mpr
  intro τ hc he
  let g := (plane a).v ∘ τ
  have hg : Continuous g := (continuous_snd.comp continuous_subtype_val).comp hc
  have hm (t) : (f (γ t),g t) ∈ L.set := by
    change Satisfies (L.u (f (γ t))).1 (L.u (f (γ t))).2 (g t)
    rw [hf,← he]
    exact (τ t).property
  let u := fun t => (⟨(f (γ t),g t),hm t⟩ : L.Total)
  have hu : Continuous u := ((f.continuous.comp γ.continuous).prodMk hg).subtype_mk _
  have hr := (returns_iff _ _).mp h u hu (fun _ => rfl)
  have hbase : (plane a).proj (τ 1) = (plane a).proj (τ 0) := by rw [he,he,γ.target,γ.source]
  exact Subtype.ext (Prod.ext hbase (congrArg L.v hr))

variable {π : Ω → Y} (hπ : IsCoveringMap π) (f : C(punctured P,Y)) (b : punctured P)

def Matches (a : Base d n m P) : Prop :=
  ∀ γ : Path b b, Returns (plane a).cover (Path.Homotopic.Quotient.mk γ) → Returns hπ (Path.Homotopic.Quotient.mk (γ.map f.continuous))

omit [T2Space Y] in
theorem exists_match [T2Space Ω] (hfin : ∀ y, (π ⁻¹' {y}).Finite) (hf : IsEmbedding f) :
    ∃ (d n m : ℕ) (a : Base d n m P), Matches hπ f b a := by
  obtain ⟨S⟩ := exists_sheets (Restriction.covering hπ hf) b (Restriction.finite hf hfin b)
  obtain ⟨n,m,a,e,he⟩ := exists_presentation S
  refine ⟨S.degree,n,m,a,fun γ hg => Restriction.returns hπ hf γ ?_⟩
  apply (returns_iff _ γ).mpr
  intro τ hc ht
  apply e.injective
  exact (returns_iff _ _).mp hg (e ∘ τ) (e.continuous.comp hc) (fun t => (he _).trans (ht t))

end
end ZilberPink.RiemannCover.Moments
