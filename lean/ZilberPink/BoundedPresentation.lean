import ZilberPink.BoundedClasses

/-!
# Bounded Hodge classes represented over the base

The parameter space has two topologies. Its Zariski topology gives
finitely many irreducible components and closed projections. In its
classical topology the class has locally constant coordinates in
some marking. If each component is classically preconnected, two
marked representatives over that component are joined by class steps.
The existence of such a parameter space is a geometric hypothesis.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter TopologicalSpace

variable {X : Type} [tX : TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (K : ℕ)

/-- A space over the base representing the bounded classes. Neither
topology on the parameter space is an instance in this definition. -/
structure BoundedPresentation where
  /-- Points of the parameter space. -/
  Y : Type
  zar : TopologicalSpace Y
  cla : TopologicalSpace Y
  /-- Projection to the base. -/
  q : Y → X
  /-- Forget the marking on a bounded class. -/
  π : V.BoundedClass K → Y
  onto : Function.Surjective π
  base : ∀ p, q (π p) = p.x
  transition : ∀ p p', π p = π p' →
    ((V.change p'.chart p.chart p.x).map (Int.castRingHom ℂ)).mulVec p.v = p'.v
  local_chart : ∀ y, ∃ i u, ∀ᶠ z in @nhds Y cla y,
    ∃ p, π p = z ∧ p.chart = i ∧ p.v = u
  noetherian : @NoetherianSpace Y zar
  closed_map : @IsClosedMap Y X zar tX q
  connected : ∀ Z ∈ @irreducibleComponents Y zar, @IsPreconnected Y cla Z

/-- Existence of a geometric presentation for each bound. -/
def HasBoundedPresentation : Prop := ∀ K : ℕ, Nonempty (V.BoundedPresentation K)

variable {V K}

namespace BoundedPresentation

variable (B : V.BoundedPresentation K)

theorem fiber_step {p p' : V.BoundedClass K} (h : B.π p = B.π p') : V.ClassStep K p p' :=
  Or.inr ⟨(B.base p).symm.trans ((congrArg B.q h).trans (B.base p')), B.transition p p' h⟩

/-- The predicate that every marking of a class is reachable from
a fixed marking is locally constant in the classical topology. -/
theorem paths {Z : Set B.Y} (hZ : @IsPreconnected B.Y B.cla Z)
    {p p' : V.BoundedClass K} (hp : B.π p ∈ Z) (hp' : B.π p' ∈ Z) :
    Relation.ReflTransGen (V.ClassStep K) p p' := by
  letI : TopologicalSpace B.Y := B.cla
  let P := fun y => ∀ b, B.π b = y → Relation.ReflTransGen (V.ClassStep K) p b
  have move (b c : V.BoundedClass K) (hi : b.chart = c.chart) (hv : b.v = c.v) :
      P (B.π b) → P (B.π c) := by
    intro hb d hd
    have hbc : V.ClassStep K b c := Or.inl ⟨hi, hv⟩
    exact ((hb b rfl).tail hbc).tail (B.fiber_step hd.symm)
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq P).mpr
    intro y
    obtain ⟨i, u, h⟩ := B.local_chart y
    obtain ⟨b, hb, hbi, hbu⟩ := h.self_of_nhds
    filter_upwards [h] with z hz
    obtain ⟨c, hc, hci, hcu⟩ := hz
    rw [← hb, ← hc]
    exact propext ⟨move c b (hci.trans hbi.symm) (hcu.trans hbu.symm),
      move b c (hbi.trans hci.symm) (hbu.trans hcu.symm)⟩
  have hstart : P (B.π p) := fun b hb => Relation.ReflTransGen.single (B.fiber_step hb.symm)
  have hend : P (B.π p') := (hl.apply_eq_of_isPreconnected hZ hp hp') ▸ hstart
  exact hend p' rfl

theorem image_preimage (Z : Set B.Y) : BoundedClass.x '' (B.π ⁻¹' Z) = B.q '' Z := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨B.π p, hp, B.base p⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p, rfl⟩ := B.onto y
    exact ⟨p, hy, (B.base p).symm⟩

end BoundedPresentation

/-- Pull back the Zariski irreducible components to the marked classes.
Only the connectivity argument uses the classical topology. -/
theorem HasBoundedPresentation.hasBoundedComponents (h : V.HasBoundedPresentation) :
    V.HasBoundedComponents := by
  classical
  intro K
  obtain ⟨B⟩ := h K
  letI : TopologicalSpace B.Y := B.zar
  letI : NoetherianSpace B.Y := B.noetherian
  have hfin : (irreducibleComponents B.Y).Finite := NoetherianSpace.finite_irreducibleComponents
  refine ⟨hfin.toFinset.image (fun Z => B.π ⁻¹' Z), ?_, ?_⟩
  · intro p
    let Z := irreducibleComponent (B.π p)
    have hZ : Z ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr (irreducibleComponent_mem_irreducibleComponents _)
    exact ⟨B.π ⁻¹' Z, Finset.mem_image.mpr ⟨Z, hZ, rfl⟩, mem_irreducibleComponent⟩
  · intro C hC
    obtain ⟨Z, hz, rfl⟩ := Finset.mem_image.mp hC
    have hZ := hfin.mem_toFinset.mp hz
    constructor
    · rw [B.image_preimage]
      exact B.closed_map Z (isClosed_of_mem_irreducibleComponents Z hZ)
    · exact fun p hp p' hp' => B.paths (B.connected Z hZ) hp hp'

end ZilberPink.Coordinates.Variation
