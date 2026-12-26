import ZilberPink.CurveSemidirectTopology
import ZilberPink.GaloisMarkAction

/-!
# Continuous sections at algebraic marks of a punctured line

Finite covers determine the correction to path transport. Its inverse
is a cocycle on the common Galois stabilizer of the two marks.
-/

namespace ZilberPink.RiemannCover

open PathCover
noncomputable section
variable {P : Finset ℂ} {x y : punctured P} (γ : Path x y)

abbrev pathGroup (x y : punctured P) := baseAut x ⊓ baseAut y

namespace pathGroup

variable (σ τ : pathGroup x y)

abbrev source : baseAut x := ⟨σ.val, σ.property.1⟩
abbrev target : baseAut y := ⟨σ.val, σ.property.2⟩

def correction : Completed y :=
  (Substitution.exists_path_correction γ (source σ) (target σ).property.1).choose

theorem travel {n} {M N : Model P n} (e : M.Conjugate σ.val N) (u : M.layer x) :
    N.turn y (correction γ σ) (N.travel γ (e.lift (source σ).property.1 u)) =
      e.lift (target σ).property.1 (M.travel γ u) :=
  (Substitution.exists_path_correction γ (source σ) (target σ).property.1).choose_spec n M N e u

theorem unique (a : Completed y)
    (ha : ∀ n (M N : Model P n) (e : M.Conjugate σ.val N) (u : M.layer x),
      N.turn y a (N.travel γ (e.lift (source σ).property.1 u)) =
        e.lift (target σ).property.1 (M.travel γ u)) : a = correction γ σ := by
  refine Presentations.separates (good := fun M => M.HasConjugates) (enough P) y fun n N hN v => ?_
  obtain ⟨M, e⟩ := hN ((source σ)⁻¹).val ((source σ)⁻¹).property.2
  obtain ⟨w, rfl⟩ := N.travel_surjective γ v
  obtain ⟨u, rfl⟩ := e.symm.lift_surjective (source σ).property.1 w
  exact (ha n M N e.symm u).trans (travel γ σ e.symm u).symm

theorem correction_mul :
    correction γ (σ*τ) = profiniteAction y (target σ) (correction γ τ) * correction γ σ := by
  refine Presentations.separates (good := fun M => M.HasConjugates) (enough P) y fun n N hN v => ?_
  obtain ⟨M, e⟩ := hN ((source σ)⁻¹).val ((source σ)⁻¹).property.2
  obtain ⟨K, d⟩ := hN ((source (σ*τ))⁻¹).val ((source (σ*τ))⁻¹).property.2
  have f : K.Conjugate τ.val M := by
    have he : ((σ*τ).val).trans σ.val.symm = τ.val := by
      change σ.val⁻¹ * (σ.val * τ.val) = _
      simp
    rw [← he]
    exact d.symm.trans e
  have hc {z : punctured P} (hs : σ.val z.val = z.val) (ht : τ.val z.val = z.val)
      (hst : (σ*τ).val z.val = z.val) (u : K.layer z) :
      d.symm.lift hst u = e.symm.lift hs (f.lift ht u) :=
    Subtype.ext (Model.Conjugate.map_trans f e.symm u.val)
  obtain ⟨w, rfl⟩ := N.travel_surjective γ v
  obtain ⟨u, rfl⟩ := d.symm.lift_surjective (source (σ*τ)).property.1 w
  erw [travel γ (σ*τ) d.symm u, hc (source σ).property.1 (source τ).property.1,
    hc (target σ).property.1 (target τ).property.1, map_mul, Equiv.Perm.mul_apply, travel γ σ e.symm,
    ← matches_profiniteAction y (target σ) (correction γ τ) n M N e.symm, travel γ τ f]
  rfl

theorem change (a : Completed x) :
    profiniteAction y (target σ) (changeCompleted γ a) =
      correction γ σ * changeCompleted γ (profiniteAction x (source σ) a) * (correction γ σ)⁻¹ := by
  refine Substitution.Matches.unique (enough P) (matches_profiniteAction _ _ _) ?_
  intro n M N e v
  obtain ⟨u, rfl⟩ := M.travel_surjective γ v
  rw [←M.travel_turn,←travel γ σ e,←travel γ σ e, matches_profiniteAction x (source σ) a n M N e,
    N.travel_turn,←Equiv.Perm.mul_apply,←Equiv.Perm.mul_apply,←map_mul,←map_mul, inv_mul_cancel_right]

end pathGroup
end
end ZilberPink.RiemannCover

/-!
## Continuity uses finite arithmetic equations and the coordinates of both fibers
-/

namespace ZilberPink.RiemannCover.pathGroup

open PathCover Set Filter
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {x y : punctured P} (γ : Path x y)
  (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ x.val) (hy : IsAlgebraic ℚ y.val)

include hx hy in
private theorem probe {n : ℕ} (N : Model P n) [ConnectedSpace N.Ω] (hN : N.IsArithmetic) :
    ∃ A : Finset ℂ, (∀ a ∈ A, IsAlgebraic ℚ a) ∧ ∀ σ τ : pathGroup x y,
      (∀ a ∈ A, (σ*τ⁻¹).val a = a) → N.turn y (correction γ σ) = N.turn y (correction γ τ) := by
  classical
  obtain ⟨A, hA, h₁⟩ := hN.finite_definition hx
  obtain ⟨B, hB, h₂⟩ := hN.finite_definition hy
  refine ⟨A ∪ B, fun a ha => (Finset.mem_union.mp ha).elim (hA a) (hB a), fun σ τ he => ?_⟩
  let g := σ*τ⁻¹
  obtain ⟨e, hx'⟩ := h₁ g.val (source g).property.2 (fun a ha => he a (Finset.mem_union_left _ ha))
  obtain ⟨_, hy'⟩ := h₂ g.val (source g).property.2 (fun a ha => he a (Finset.mem_union_right _ ha))
  have ex (u : N.layer x) : e.lift (source g).property.1 u = u := Subtype.ext (hx' u)
  have ey (v : N.layer y) : e.lift (target g).property.1 v = v := Subtype.ext (hy' v)
  rw [show σ = g*τ from (inv_mul_cancel_right σ τ).symm, correction_mul, map_mul]
  apply Equiv.ext
  intro v
  obtain ⟨u, rfl⟩ := N.travel_surjective γ v
  have ht := travel γ g e u
  rw [ex, ey] at ht
  rw [Equiv.Perm.mul_apply, ht]
  simpa only [ey] using (matches_profiniteAction y (target g) (correction γ τ) n N N e (N.travel γ u)).symm

include hP hx hy

theorem correction_congr {σ τ : pathGroup x y}
    (he : ∀ a, IsAlgebraic ℚ a → σ.val a = τ.val a) : correction γ σ = correction γ τ := by
  refine Presentations.separates (good := fun M => M.IsArithmetic ∧ ConnectedSpace M.Ω)
    (arithmetic_presentations hP) y fun n M hM u => ?_
  letI := hM.2
  obtain ⟨A, hA, h⟩ := probe γ hx hy M hM.1
  rw [h σ τ (fun a ha => (he _ (IsAlgebraic.algHom τ.val.symm.toRingHom.toRatAlgHom (hA a ha))).trans
    (τ.val.apply_symm_apply a))]

theorem continuous_correction {X : Type*} [TopologicalSpace X] (f : X → pathGroup x y)
    (hf : ∀ a, IsAlgebraic ℚ a → ∀ t, ∀ᶠ s in 𝓝 t, (f s).val a = (f t).val a) :
    Continuous (fun t => correction γ (f t)) := by
  refine Presentations.continuous_of_turn (good := fun M => M.IsArithmetic ∧ ConnectedSpace M.Ω)
    (arithmetic_presentations hP) fun n M hM u => ?_
  letI := hM.2
  obtain ⟨A, hA, h⟩ := probe γ hx hy M hM.1
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hs : ∀ᶠ s in 𝓝 t, ∀ a ∈ A, (f s * (f t)⁻¹).val a = a := by
    refine (eventually_all_finite A.finite_toSet).mpr fun a ha => ?_
    filter_upwards [hf _ (IsAlgebraic.algHom (f t).val.symm.toRingHom.toRatAlgHom (hA a ha)) t] with s he
    exact he.trans ((f t).val.apply_symm_apply a)
  refine (continuousAt_const (y := M.turn y (correction γ (f t)) u)).congr_of_eventuallyEq ?_
  filter_upwards [hs] with s he
  rw [h _ _ he]

end
end ZilberPink.RiemannCover.pathGroup

/-!
## Sections in the split arithmetic group based at y, for paths from x to y
-/

namespace ZilberPink.RiemannCover

open PathCover Filter SemidirectProduct Coordinates.CurveAction
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {x y : punctured P}
  (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ x.val) (hy : IsAlgebraic ℚ y.val)
  (γ : Path x y) (H : Subgroup GalQ) (hX : H ≤ galoisGroup x) (hY : H ≤ galoisGroup y)

namespace pathGroup

def lift (g : H) : pathGroup x y := by
  let k : galoisGroup y := ⟨g.val, hY g.property⟩
  let σ := extension k
  let a : Kbar := ⟨x.val, mem_algebraicClosure_iff.mpr hx⟩
  have he := (mem_galoisGroup hP hx g.val).mp (hX g.property)
  exact ⟨σ.val,⟨(extends_extension k a).trans (he.1 a rfl), σ.property.2⟩, σ.property⟩

theorem extends_lift (g : H) : Extends (lift hP hx H hX hY g).val g.val :=
  extends_extension (z := y) ⟨g.val, hY g.property⟩

include hP hx hy in
theorem correction_eq {g : GalQ} {σ τ : pathGroup x y}
    (hs : Extends σ.val g) (ht : Extends τ.val g) : correction γ σ = correction γ τ := by
  refine correction_congr γ hP hx hy fun a ha => ?_
  let b : Kbar := ⟨a, mem_algebraicClosure_iff.mpr ha⟩
  exact (hs b).trans (ht b).symm

end pathGroup
open pathGroup

/-- The inverse correction gives a left cocycle for the action based at y. -/
def pathSection : H →* Total (galoisAction hP hy) := by
  let f := pathGroup.lift hP hx H hX hY
  refine MonoidHom.mk' (fun g => ⟨(correction γ (f g))⁻¹,⟨g.val, hY g.property⟩⟩) fun g k => ?_
  apply SemidirectProduct.ext
  · change (correction γ (f (g*k)))⁻¹ = (correction γ (f g))⁻¹ *
      profiniteAction y (target (f g)) (correction γ (f k))⁻¹
    have hs (g : H) : Extends (f g).val g.val := extends_lift hP hx H hX hY g
    rw [correction_eq hP hx hy γ (τ := f g * f k) (hs (g*k)) ((hs g).mul (hs k)),
      correction_mul, mul_inv_rev, map_inv]
  · rfl

theorem pathSection_right (g : H) :
    (pathSection hP hx hy γ H hX hY g).right = ⟨g.val, hY g.property⟩ := rfl

theorem pathSection_left (g : H) (σ : pathGroup x y) (hs : Extends σ.val g.val) :
    (pathSection hP hx hy γ H hX hY g).left = (correction γ σ)⁻¹ :=
  congrArg Inv.inv (correction_eq hP hx hy γ (extends_lift hP hx H hX hY g) hs)

theorem continuous_pathSection : Continuous (pathSection hP hx hy γ H hX hY) := by
  have hc : Continuous (fun g => correction γ (pathGroup.lift hP hx H hX hY g)) := by
    refine continuous_correction γ hP hx hy _ fun a ha t => ?_
    let b : Kbar := ⟨a, mem_algebraicClosure_iff.mpr ha⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually (galois_eventually_eq b t.val)] with g hg
    exact (extends_lift hP hx H hX hY g b).trans
      ((congrArg Subtype.val hg).trans (extends_lift hP hx H hX hY t b).symm)
  exact continuous_induced_rng.mpr (hc.inv.prodMk (continuous_subtype_val.subtype_mk _))

theorem pathSection_conj (g : H) (u : Completed x) :
    pathSection hP hx hy γ H hX hY g * inl (changeCompleted γ u) *
      (pathSection hP hx hy γ H hX hY g)⁻¹ =
      inl (changeCompleted γ (galoisAction hP hx ⟨g.val, hX g.property⟩ u)) := by
  let σ := pathGroup.lift hP hx H hX hY g
  rw [galoisAction_eq hP hx _ (source σ) (extends_lift hP hx H hX hY g), mul_inv_eq_iff_eq_mul]
  apply SemidirectProduct.ext
  · change (correction γ σ)⁻¹ * profiniteAction y (target σ) (changeCompleted γ u) =
      changeCompleted γ (profiniteAction x (source σ) u) * galoisAction hP hy 1 (correction γ σ)⁻¹
    rw [pathGroup.change, map_one]
    simp [mul_assoc]
  · simp

end
end ZilberPink.RiemannCover

/-!
## Changing the connector conjugates the section by an ordinary geometric loop
-/

namespace ZilberPink.RiemannCover

open PathCover SemidirectProduct Path.Homotopic.Quotient pathGroup
noncomputable section
variable {P : Finset ℂ} {x y : punctured P}

def connectorLoop (γ δ : Path x y) : Loops y :=
  FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk γ).symm.trans (Path.Homotopic.Quotient.mk δ))

private theorem Model.travel_change {n} (M : Model P n) (γ δ : Path x y) (v : M.layer x) :
    M.travel δ v = M.turn y (Trace.eta _ (connectorLoop γ δ)) (M.travel γ v) := by
  rw [M.turn_eta]
  change _ = M.S.cover.monodromy ((Path.Homotopic.Quotient.mk γ).symm.trans (Path.Homotopic.Quotient.mk δ)) (M.S.cover.monodromy (Path.Homotopic.Quotient.mk γ) v)
  rw [← M.S.cover.monodromy_trans_apply,← trans_assoc, trans_symm, refl_trans]
  rfl

theorem pathGroup.correction_path (γ δ : Path x y) (σ : pathGroup x y) :
    let l := Trace.eta _ (connectorLoop γ δ)
    correction δ σ = profiniteAction y (target σ) l * correction γ σ * l⁻¹ := by
  intro l
  symm
  refine unique δ σ _ fun n M N e u => ?_
  rw [N.travel_change γ δ, M.travel_change γ δ,← Equiv.Perm.mul_apply,← map_mul,
    inv_mul_cancel_right, map_mul, Equiv.Perm.mul_apply, travel γ σ e]
  exact (matches_profiniteAction y (target σ) l n M N e _).symm

variable (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ x.val) (hy : IsAlgebraic ℚ y.val)
  (γ δ : Path x y) (H : Subgroup GalQ) (hX : H ≤ galoisGroup x) (hY : H ≤ galoisGroup y)

theorem pathSection_path (g : H) :
    let l := Trace.eta _ (connectorLoop γ δ)
    pathSection hP hx hy δ H hX hY g =
      inl l * pathSection hP hx hy γ H hX hY g * (inl l)⁻¹ := by
  intro l
  let σ := pathGroup.lift hP hx H hX hY g
  rw [eq_mul_inv_iff_mul_eq]
  apply SemidirectProduct.ext
  · change (correction δ σ)⁻¹ * profiniteAction y (target σ) l =
      l * galoisAction hP hy 1 (correction γ σ)⁻¹
    rw [correction_path γ δ, map_one, mul_inv_rev, mul_inv_rev, inv_inv,← mul_assoc, inv_mul_cancel_right]
    rfl
  · simp [pathSection_right]

theorem pathSection_refl (g : H) :
    pathSection hP hx hx (Path.refl x) H hX hX g = inr ⟨g.val, hX g.property⟩ := by
  let σ := pathGroup.lift hP hx H hX hX g
  have he : 1 = correction (Path.refl x) σ := by
    refine unique _ _ _ fun n M N e u => ?_
    simp [Model.travel, N.S.cover.monodromy_refl, M.S.cover.monodromy_refl]
  apply SemidirectProduct.ext
  · change (correction (Path.refl x) σ)⁻¹ = 1
    rw [← he, inv_one]
  · rfl

end
end ZilberPink.RiemannCover
