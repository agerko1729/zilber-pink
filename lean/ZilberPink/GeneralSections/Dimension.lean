import ZilberPink.GlobalCounts.Degree
import ZilberPink.PGAmbientGraph

/-!
# Very general sections by hyperplanes

In the row space a single nonzero polynomial suffices for pure
dimension d and for every component to meet a prescribed open.
Use successive hyperplanes and the geometric degree.
-/

namespace ZilberPink.Coordinates.LinearDegree

open Set MvPolynomial
open private stack planes_stack eval_stack witness one plane plane_closed lower exists_planes
  from ZilberPink.GlobalCounts.Hyperplanes
noncomputable section
variable {B : ModelObj} {Y : Subvariety B.X} {m n : ℕ}

private theorem specialize_row {p : Pol (m+1) n} (hp : p ≠ 0) :
    ∃ q : Pol m n, q ≠ 0 ∧ ∀ w, eval w q ≠ 0 →
      ∃ r : MvPolynomial (Fin n) ℂ, r ≠ 0 ∧ ∀ u, eval u r = eval (stack u w) p := by
  obtain ⟨u, w, h⟩ := witness hp
  let q : Pol m n := bind₁ (stack (fun i => C (u i)) X) p
  have he v : eval v q = eval (stack u v) p := by
    dsimp only [q]
    rw [eval_stack]
    simp
  refine ⟨q, by intro e; rw [← he, e, map_zero] at h; exact h rfl, fun v hv => ?_⟩
  let r : MvPolynomial (Fin n) ℂ := bind₁ (stack X (fun i => C (v i))) p
  have he' a : eval a r = eval (stack a v) p := by
    dsimp only [r]
    rw [eval_stack]
    simp
  exact ⟨r, fun e => hv (by rw [he, ←he', e, map_zero]), he'⟩

private theorem section_lower (v : Rows m B.n) : IsClosed (planes B v) ∧
    ∀ (Y : Subvariety B.X) (x : B.X), x ∈ (Y : Set B.X) → x ∈ planes B v →
      ∃ Z ≤ Y, (Z : Set B.X) ⊆ planes B v ∧ x ∈ (Z : Set B.X) ∧ sdim Y ≤ sdim Z + m := by
  induction m with
  | zero =>
    have hv : planes B v = univ := by ext; simp [planes]
    rw [hv]
    exact ⟨isClosed_univ, fun Y _ hx _ => ⟨Y, le_rfl, subset_univ _, hx, by simp⟩⟩
  | succ m ih =>
    let u := fun i => v (0, i)
    let w : Rows m B.n := fun j => v (j.1.succ, j.2)
    have he : v = stack u w := by
      funext ⟨i, j⟩
      exact Fin.cases rfl (fun _ => rfl) i
    rw [he, planes_stack]
    obtain ⟨h, hl⟩ := ih w
    refine ⟨(plane_closed u).inter h, fun Y x hy hx => ?_⟩
    obtain ⟨D, hD, hd, hxD, hdD⟩ := lower u Y x hy hx.1
    obtain ⟨T, hT, ht, hxT, hdT⟩ := hl D x hxD hx.2
    exact ⟨T, hT.trans hD, subset_inter (Subset.trans hT hd) ht, hxT, by omega⟩

private theorem degree_away {D : Set B.X} (hD : IsClosed D) (hY : ¬(Y : Set B.X) ⊆ D)
    (hd : sdim Y = (m : ℤ)) :
    ∃ p : Pol m B.n, p ≠ 0 ∧ ∀ v, eval v p ≠ 0 →
      let S := (Y : Set B.X) ∩ planes B v
      S.Nonempty ∧ S.Finite ∧ S ⊆ Dᶜ := by
  have he : (sdim Y).toNat = m := by omega
  obtain ⟨hx, hn⟩ := degree_spec B Y
  have hy := degree_on_open B Y hD hY
  unfold HasDegree at hx
  rw [he] at hx hy
  obtain ⟨p, hp, h⟩ := hx
  obtain ⟨q, hq, h'⟩ := hy
  refine ⟨p*q, mul_ne_zero hp hq, fun v hv => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hv
  obtain ⟨ha, he⟩ := h v hv.1
  obtain ⟨hb, he'⟩ := h' v hv.2
  have heq : ((Y : Set B.X) \ D) ∩ planes B v = (Y : Set B.X) ∩ planes B v :=
    Set.eq_of_subset_of_ncard_le (inter_subset_inter_left _ (fun _ h => h.1)) (by omega) ha
  exact ⟨Set.nonempty_of_ncard_ne_zero (he.trans_ne hn.ne'), ha, fun _ hx => (heq.symm ▸ hx).1.2⟩

private theorem finite_dim_zero {T : Subvariety B.X} (h : (T : Set B.X).Finite) : sdim T = 0 := by
  letI := B.M.t1
  obtain ⟨x, hx⟩ := T.isIrreducible.1
  have hle : (T : Set B.X) ⊆ {x} := by
    by_contra hn
    obtain ⟨y, hy, hn⟩ := not_subset.mp hn
    obtain ⟨z, hz, h₁, h₂⟩ := T.isIrreducible.2 ((T : Set B.X) \ {x})ᶜ ({x}ᶜ)
      (h.subset (fun _ h => h.1)).isClosed.isOpen_compl isClosed_singleton.isOpen_compl
      ⟨x, hx, by simp⟩ ⟨y, hy, hn⟩
    exact h₁ ⟨hz, h₂⟩
  have he : T = point x := le_antisymm hle (singleton_subset_iff.mpr hx)
  rw [he, B.point_dim]

end
end ZilberPink.Coordinates.LinearDegree

namespace ZilberPink.Coordinates.LinearDegree
open Set MvPolynomial
open private exists_planes from ZilberPink.GlobalCounts.Hyperplanes
noncomputable section
variable {B : ModelObj} {m n : ℕ}

/-- A property of coefficient rows holding outside a countable union
of proper algebraic hypersurfaces. -/
def VeryGeneral {m n : ℕ} (P : Rows m n → Prop) : Prop :=
  ∃ F : Set (Pol m n), F.Countable ∧ (∀ p ∈ F, p ≠ 0) ∧ ∀ v, (∀ p ∈ F, eval v p ≠ 0) → P v

theorem VeryGeneral.mono {P Q : Rows m n → Prop} (h : VeryGeneral P) (he : ∀ v, P v → Q v) :
    VeryGeneral Q := by
  obtain ⟨F, hc, hn, hv⟩ := h
  exact ⟨F, hc, hn, fun v hh => he v (hv v hh)⟩

theorem VeryGeneral.both {P Q : Rows m n → Prop} (h : VeryGeneral P) (k : VeryGeneral Q) :
    VeryGeneral (fun v => P v ∧ Q v) := by
  obtain ⟨F, hc, hn, hv⟩ := h
  obtain ⟨G, hc', hn', hv'⟩ := k
  exact ⟨F ∪ G, hc.union hc', fun p hp => hp.elim (hn p) (hn' p),
    fun v he => ⟨hv v (fun p hp => he p (.inl hp)), hv' v (fun p hp => he p (.inr hp))⟩⟩

theorem VeryGeneral.avoid {P : Rows m B.n → Prop} (h : VeryGeneral P)
    {G : Set (Pol m B.n)} (hc : G.Countable) (hn : ∀ p ∈ G, p ≠ 0) :
    ∃ v, P v ∧ ∀ p ∈ G, eval v p ≠ 0 := by
  obtain ⟨F, hc', hn', he⟩ := h
  obtain ⟨v, hv, _⟩ := exists_planes B m countable_empty (hc'.union hc)
    (fun p hp => hp.elim (hn' p) (hn p))
  exact ⟨v, he v (fun p hp => hv p (.inl hp)), fun p hp => hv p (.inr hp)⟩

theorem VeryGeneral.realized {P : Rows m B.n → Prop} (h : VeryGeneral P) : ∃ v, P v := by
  obtain ⟨v, hv, -⟩ := h.avoid (B := B) countable_empty (by simp)
  exact ⟨v, hv⟩

end
end ZilberPink.Coordinates.LinearDegree

/-!
## Linear sections of prescribed dimension

One nonzero polynomial suffices for all components to have
the expected dimension and meet a given nonempty open.
-/

namespace ZilberPink.Coordinates.LinearDegree

open Set MvPolynomial
open private stack planes_stack one plane lower from ZilberPink.GlobalCounts.Hyperplanes

noncomputable section
variable {B : ModelObj} {Y : Subvariety B.X} {m d : ℕ}

/-- The pointwise lower bound gives a finite cover by components of
sufficient dimension. Irreducibility and maximality give the same
lower bound for every component. -/
theorem planes_component_lower {v : Rows m B.n} {C : Subvariety B.X}
    (hC : C ∈ maximalMembers (inside ((Y : Set B.X) ∩ planes B v))) :
    sdim Y ≤ sdim C + m := by
  letI := B.M.noetherian
  obtain ⟨hcl, hlower⟩ := section_lower v
  have hs := Y.isClosed.inter hcl
  let G := {Z ∈ maximalMembers (inside ((Y : Set B.X) ∩ planes B v)) | sdim Y ≤ sdim Z + m}
  have hG : G.Finite := (finite_maximalMembers_inside hs).subset (fun _ h => h.1)
  letI := hG.to_subtype
  have hc (x : B.X) (hx : x ∈ (C : Set B.X)) : ∃ Z : G, x ∈ (Z.val : Set B.X) := by
    obtain ⟨T, hT, ht, hxT, hd⟩ := hlower Y x (hC.1 hx).1 (hC.1 hx).2
    obtain ⟨Z, hZ, hl⟩ := exists_maximal_inside hs (show T ∈ inside _ from subset_inter hT ht)
    have := (sdim_strictMono B.smooth.1).monotone hl
    exact ⟨⟨Z, hZ, by omega⟩, hl hxT⟩
  obtain ⟨Z, hZ⟩ := Cover.one_member C.isIrreducible (fun Z : G => (Z.val : Set B.X))
    (fun Z => Z.val.isClosed) hc
  have he := (show C ≤ Z.val from hZ).eq_or_lt.resolve_right (hC.2 _ Z.property.1.1)
  exact he.symm ▸ Z.property.2

/-- Starting from complementary sections, specialize one row at a
time. A further generic hyperplane meets any chosen component.
Inside that component the cut contains a component of the smaller
section, so the prescribed open still meets it. -/
theorem section_polynomial (hm : sdim Y = (m : ℤ) + (d : ℤ))
    {D : Set B.X} (hD : IsClosed D) (hY : ¬(Y : Set B.X) ⊆ D) :
    ∃ q : Pol m B.n, q ≠ 0 ∧ ∀ v, eval v q ≠ 0 →
      IsClosed (planes B v) ∧ ((Y : Set B.X) ∩ planes B v).Nonempty ∧
      ∀ C ∈ maximalMembers (inside ((Y : Set B.X) ∩ planes B v)),
        sdim C = (d : ℤ) ∧ ¬(C : Set B.X) ⊆ D := by
  induction d generalizing m with
  | zero =>
    obtain ⟨p, hp, he⟩ := degree_away (m := m) hD hY (by omega)
    refine ⟨p, hp, fun v hv => ?_⟩
    obtain ⟨hn, hf, ho⟩ := he v hv
    refine ⟨(section_lower v).1, hn, fun C hC => ?_⟩
    obtain ⟨x, hx⟩ := C.isIrreducible.1
    exact ⟨finite_dim_zero (hf.subset hC.1), fun h => ho (hC.1 hx) (h hx)⟩
  | succ d ih =>
    letI := B.M.noetherian
    obtain ⟨p, hp, he⟩ := ih (m := m+1) (by omega)
    obtain ⟨q, hq, hh⟩ := specialize_row hp
    refine ⟨q, hq, fun v hv => ?_⟩
    obtain ⟨r, hr, he'⟩ := hh v hv
    have hgood (C : Subvariety B.X) := one B (countable_singleton C) (countable_singleton r)
      (fun _ h => (mem_singleton_iff.mp h).symm ▸ hr)
    obtain ⟨u, hu, _⟩ := hgood Y
    have hx := (he (stack u v) (by rw [←he']; exact hu r (mem_singleton _))).2.1
    rw [planes_stack] at hx
    refine ⟨(section_lower v).1, hx.mono (inter_subset_inter_right _ inter_subset_right), fun C hC => ?_⟩
    have hc := planes_component_lower hC
    obtain ⟨w, hw, _, hhit⟩ := hgood C
    obtain ⟨x, hx, hwx⟩ := hhit C (mem_singleton _) (by omega)
    obtain ⟨hcl, _, hdim⟩ := he (stack w v) (by rw [←he']; exact hw r (mem_singleton _))
    obtain ⟨Z, hZ, hzw, _, hd⟩ := lower w C x hx hwx
    have hz : Z ∈ inside ((Y : Set B.X) ∩ planes B (stack w v)) := by
      rw [planes_stack]
      exact fun _ ht => ⟨(hC.1 (hZ ht)).1, hzw ht, (hC.1 (hZ ht)).2⟩
    obtain ⟨T, hT, ht⟩ := exists_maximal_inside (Y.isClosed.inter hcl) hz
    obtain ⟨htd, hto⟩ := hdim T hT
    have hzt : Z = T := ht.eq_or_lt.resolve_right (fun h => by
      have := sdim_strictMono B.smooth.1 h
      omega)
    subst T
    exact ⟨by omega, fun h => hto (Subset.trans hZ h)⟩

/-- Pull the sections back under a regular map with a regular retraction,
for instance the diagonal embedding into the Segre square. -/
theorem embedded_section_polynomial {D : ModelObj} {f : B.X → D.X} {g : D.X → B.X}
    (hf : B.M.RegularInCharts D.M f) (hg : D.M.RegularInCharts B.M g)
    (he : Function.LeftInverse g f)
    (hm : sdim (whole B.X) = (m : ℤ) + (d : ℤ))
    {U : Set B.X} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ p : Pol m D.n, p ≠ 0 ∧ ∀ v, eval v p ≠ 0 → IsClosed (f ⁻¹' planes D v) ∧
      (f ⁻¹' planes D v).Nonempty ∧
      ∀ C ∈ maximalMembers (inside (f ⁻¹' planes D v)), sdim C = (d : ℤ) ∧ ((C : Set B.X) ∩ U).Nonempty := by
  let Y := hf.imageClosure (whole B.X)
  have hy : ∀ y ∈ (Y : Set D.X), f (g y) = y := by
    refine closure_minimal ?_ ((hf.comp hg).isClosed_equalizer D.M.regular_id)
    rintro y ⟨x, -, rfl⟩
    exact congrArg f (he x)
  have hle (C : Subvariety B.X) : C ≤ hg.imageClosure (hf.imageClosure C) := by
    intro x hx
    exact subset_closure ⟨f x, subset_closure ⟨x, hx, rfl⟩, he x⟩
  have hdim (C : Subvariety B.X) : sdim (hf.imageClosure C) = sdim C :=
    le_antisymm (hf.sdim_imageClosure_le C)
      (((sdim_strictMono B.smooth.1).monotone (hle C)).trans (hg.sdim_imageClosure_le _))
  have hne : ¬(Y : Set D.X) ⊆ g ⁻¹' Uᶜ := by
    obtain ⟨x, hx⟩ := hn
    intro h
    have h' : g (f x) ∉ U := h (subset_closure ⟨x, mem_univ _, rfl⟩)
    exact h' ((he x).symm ▸ hx)
  obtain ⟨p, hpn, hp⟩ := section_polynomial (B := D) (Y := Y) ((hdim _).trans hm)
    (ho.isClosed_compl.preimage hg.continuous) hne
  refine ⟨p, hpn, fun v hv => ?_⟩
  obtain ⟨hcl, ⟨y, hY, hp⟩, h⟩ := hp v hv
  have hcut := hcl.preimage hf.continuous
  refine ⟨hcut, ⟨g y, by change f (g y) ∈ planes D v; rwa [hy y hY]⟩, fun C hC => ?_⟩
  letI := D.M.noetherian
  have hc' : hf.imageClosure C ∈ inside ((Y : Set D.X) ∩ planes D v) :=
    subset_inter (closure_mono (image_mono (le_whole C))) (closure_minimal (image_subset_iff.mpr hC.1) hcl)
  obtain ⟨Z, hZ, hle'⟩ := exists_maximal_inside (Y.isClosed.inter hcl) hc'
  have hl : hg.imageClosure Z ∈ inside (f ⁻¹' planes D v) := by
    apply closure_minimal _ hcut
    rintro _ ⟨z, hz, rfl⟩
    change f (g z) ∈ planes D v
    rw [hy z (hZ.1 hz).1]
    exact (hZ.1 hz).2
  have hl' : hg.imageClosure Z ≤ C := by
    have h' : C ≤ hg.imageClosure Z := (hle C).trans (closure_mono (image_mono hle'))
    exact ((lt_or_eq_of_le h').resolve_left (hC.2 _ hl)).ge
  have hz : Z ≤ hf.imageClosure C := by
    intro z hz
    exact subset_closure ⟨g z, hl' (subset_closure ⟨z, hz, rfl⟩), hy z (hZ.1 hz).1⟩
  obtain ⟨hc, hn⟩ := h Z hZ
  obtain ⟨z, hh, hU⟩ := not_subset.mp hn
  exact ⟨(hdim C).symm.trans ((congrArg sdim (le_antisymm hle' hz)).trans hc),
    g z, hl' (subset_closure ⟨z, hh, rfl⟩), not_not.mp hU⟩

/-- A nonempty closed section of pure dimension `d`. -/
def PureSection (B : ModelObj) (d : ℕ) (s : Set B.X) : Prop :=
  IsClosed s ∧ s.Nonempty ∧ ∀ C ∈ maximalMembers (inside s), sdim C = (d : ℤ)

/-- The one-dimensional case. -/
abbrev CurveSection (B : ModelObj) := PureSection B 1

theorem very_general_pure_sections {D : ModelObj} {f : B.X → D.X} {g : D.X → B.X}
    (hf : B.M.RegularInCharts D.M f) (hg : D.M.RegularInCharts B.M g)
    (he : Function.LeftInverse g f)
    (hm : sdim (whole B.X) = (m : ℤ) + (d : ℤ))
    {U : Set B.X} (ho : IsOpen U) (hn : U.Nonempty) :
    VeryGeneral fun v : Rows m D.n => PureSection B d (f ⁻¹' planes D v) ∧
      ∀ C ∈ maximalMembers (inside (f ⁻¹' planes D v)), ((C : Set B.X) ∩ U).Nonempty := by
  obtain ⟨p, hp, h⟩ := embedded_section_polynomial hf hg he hm ho hn
  refine ⟨{p}, countable_singleton _, by simpa, fun v hv => ?_⟩
  obtain ⟨hc, hne, he⟩ := h v (hv _ (mem_singleton _))
  exact ⟨⟨hc, hne, fun C hC => (he C hC).1⟩, fun C hC => (he C hC).2⟩

end
end ZilberPink.Coordinates.LinearDegree

/-!
## Expected dimension on a prescribed open

To test a component of any given dimension, use a countable Zariski
dense family of complementary linear sections, chosen independently
of the component. After this cut the empty-incidence test suffices.
-/

namespace ZilberPink.Coordinates.LinearDegree
open Set MvPolynomial
open private plane plane_closed exists_planes from ZilberPink.GlobalCounts.Hyperplanes

noncomputable section

variable {B : ModelObj} {Y : Subvariety B.X} {k m n t : ℕ}

/-- Intersect countably many very general conditions on the same rows. -/
theorem VeryGeneral.all {I : Type} [Countable I] {P : I → Rows m n → Prop}
    (h : ∀ i, VeryGeneral (P i)) : VeryGeneral fun v => ∀ i, P i v := by
  choose F hc hn he using h
  refine ⟨⋃ i, F i, countable_iUnion hc, ?_, fun v hv i => he i v fun p hp =>
    hv p (mem_iUnion_of_mem i hp)⟩
  rintro p hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  exact hn i p hi

private def cutRows (Y : Subvariety B.X) (t : ℕ) : Set (Rows t B.n) :=
  {r | IsClosed (planes B r) ∧ ∀ Z ≤ Y, (Z : Set B.X) ⊆ planes B r → sdim Z + t ≤ sdim Y}

private theorem cutRows_hit (Y : Subvariety B.X) (t : ℕ) (p : Pol t B.n) (hp : p ≠ 0) :
    ∃ v ∈ cutRows (B := B) Y t, eval v p ≠ 0 := by
  obtain ⟨v, hv, he, _⟩ := exists_planes B t (countable_singleton Y) (countable_singleton p) (by simpa)
  exact ⟨v, ⟨he.1, he.2.1 Y (mem_singleton _)⟩, hv p (mem_singleton _)⟩

private theorem countable_rows (Y : Subvariety B.X) (t : ℕ) :
    ∃ F : Set (Rows t B.n), F.Countable ∧ F ⊆ cutRows (B := B) Y t ∧
      ∀ p : Pol t B.n, p ≠ 0 → ∃ v ∈ F, eval v p ≠ 0 := by
  let I := cutRows (B := B) Y t
  obtain ⟨S, hc, hs⟩ := TopologicalSpace.exists_countable_dense I
  refine ⟨Subtype.val '' S, hc.image _, by rintro _ ⟨v, -, rfl⟩; exact v.property, fun p hp => ?_⟩
  have h : IsOpen {v : I | eval v.val p ≠ 0} :=
    isOpen_ne_fun ((p.continuous_eval).comp continuous_subtype_val) continuous_const
  obtain ⟨v, hv, hp⟩ := cutRows_hit (B := B) Y t p hp
  obtain ⟨w, hw, he⟩ := hs.exists_mem_open h ⟨⟨v, hv⟩, hp⟩
  exact ⟨w.val, mem_image_of_mem _ hw, he⟩

variable (s : Rows m n → Set B.X) {U : Set B.X} (ho : IsOpen U) (b : ℤ)
    (h : ∀ T : Subvariety B.X, sdim T < b →
      VeryGeneral (fun v => Disjoint (s v ∩ U) (T : Set B.X)))

include ho h in
private theorem expected_at_dim (Y : Subvariety B.X) (t : ℕ) :
    VeryGeneral fun v => ∀ Z ≤ Y, sdim Z = t → (Z : Set B.X) ⊆ s v →
      ((Z : Set B.X) ∩ U).Nonempty → b ≤ sdim Y - sdim Z := by
  by_cases hh : b + t ≤ sdim Y
  · exact ⟨∅, countable_empty, by simp, fun _ _ _ _ hZ _ _ => by omega⟩
  letI := B.M.noetherian
  obtain ⟨F, hc, hF, hf⟩ := countable_rows (B := B) Y t
  let I := ⋃ r ∈ F, maximalMembers (inside ((Y : Set B.X) ∩ planes B r))
  have hi : I.Countable :=
    hc.biUnion fun r hr => (finite_maximalMembers_inside (Y.isClosed.inter (hF hr).1)).countable
  letI := hi.to_subtype
  have hl (T : I) : sdim T.val < b := by
    obtain ⟨r, hr, ht⟩ := mem_iUnion₂.mp T.property
    have := (hF hr).2 T.val (ht.1.trans inter_subset_left) (ht.1.trans inter_subset_right)
    omega
  apply (VeryGeneral.all (fun T : I => h _ (hl T))).mono
  intro v hv Z hZ hd hs hz
  have hne : ¬(Z : Set B.X) ⊆ Uᶜ := by
    obtain ⟨x, hx, hu⟩ := hz
    exact fun e => e hx hu
  obtain ⟨p, hp, he⟩ := degree_away (B := B) ho.isClosed_compl hne hd
  obtain ⟨r, hr, hn⟩ := hf p hp
  obtain ⟨⟨x, hx, hx'⟩, _, hu⟩ := he r hn
  obtain ⟨T, hT, hxt⟩ := exists_maximal_inside (Y.isClosed.inter (hF hr).1)
    (show point x ∈ inside _ from singleton_subset_iff.mpr ⟨hZ hx, hx'⟩)
  let j : I := ⟨T, mem_iUnion₂.mpr ⟨r, hr, hT⟩⟩
  exact (disjoint_left.mp (hv j) ⟨hs hx, not_not.mp (hu ⟨hx, hx'⟩)⟩ (hxt rfl)).elim

include ho h in
/-- Avoidance of small subvarieties forces the expected dimension bound
on every incidence meeting the open, for a countable list of inputs. -/
theorem expected_codimension {S : Set (Subvariety B.X)} (hS : S.Countable) :
    VeryGeneral fun v => ∀ Y ∈ S, ∀ Z ≤ Y, (Z : Set B.X) ⊆ s v →
      ((Z : Set B.X) ∩ U).Nonempty → b ≤ sdim Y - sdim Z := by
  letI := hS.to_subtype
  apply (VeryGeneral.all fun i : S × ℕ => expected_at_dim s ho b h i.1.val i.2).mono
  exact fun _ he Y hY Z hZ hs hu => he (⟨Y, hY⟩, (sdim Z).toNat) Z hZ
    (Int.toNat_of_nonneg (Int.natCast_nonneg _)).symm hs hu

end
end ZilberPink.Coordinates.LinearDegree
