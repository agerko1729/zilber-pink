import ZilberPink.PureVariations.Variations
import ZilberPink.PureVariations.ClassicalTopology
import ZilberPink.SheafComparison.Locus

/-!
# Presentations of a variation on a classical variety

The complex topology and the analytic plots are intrinsic. The chosen
markings and polarization can be held fixed while changing the algebraic
embedding. In that case the two atlases are related by regular pullback.
-/

namespace ZilberPink.Coordinates.PureVariations

open Function Set Filter TopologicalSpace CategoryTheory Opposite LatticeSheaf
open scoped Topology TensorProduct
noncomputable section

def ClassicalBase.plotSpace (S : ClassicalBase) : PlotSpace where
  space := S.analyticBase
  plot g := S.Plot (S.value ∘ g)

private def spaceOn (X : Type) (t : TopologicalSpace X)
    (L : ∀ {d : ℕ}, (Vec d → X) → Prop) : PlotSpace := ⟨@TopCat.of X t, @L⟩

variable {S : ClassicalBase} (P : S.Presentation)

theorem ClassicalBase.Presentation.plots_eq : @S.Plot = @P.M.Plot :=
  funext fun _ => funext fun g => propext (P.plot_iff g)

theorem ClassicalBase.Presentation.plotSpace_eq : S.plotSpace = modelSpace P.M :=
  congrArg₂ (spaceOn S.X) P.pointsTopology_eq P.plots_eq

variable {T U : PlotSpace} {r : ℕ}

/-- Auxiliary choices on the intrinsic space. These supplement the
original filtration, never replace its lattice. -/
structure Framed (T : PlotSpace) (r : ℕ) where
  D : FilteredLattice T
  valid : IsVariation D
  e : Frames D.lattice.presheaf r
  label : Fin r → ℤ
  Q : T.space → Matrix (Fin r) (Fin r) ℚ
  form : ∀ x, ComplexStalk D.lattice.presheaf x → ComplexStalk D.lattice.presheaf x → ℂ
  flat : ∀ (i x : T.space) (h : x ∈ e.U i) u v,
    pairing (Q i) ((e.marking i).complexCoordinates h u)
      ((e.marking i).complexCoordinates h v) = form x u v
  pure : ∀ (i x : T.space), x ∈ e.U i → ∃ A : Mat r,
    Polarized D.weight label (Q i) A ∧ ∀ p, step label A p = e.chartStep D.F i x p

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

def framed (E : StalkVariation M r) : Framed (modelSpace M) r :=
  ⟨unmark E, unmark_variation E, E.frames, E.label, E.Q, E.form, E.flat, E.pure⟩

def Framed.stalk [IrreducibleSpace X] (L : Framed (modelSpace M) r)
    (hs : M.Smooth) : StalkVariation M r where
  lattice := L.D.lattice
  frames := L.e
  weight := L.D.weight
  label := L.label
  F := L.D.F
  form := L.form
  Q := L.Q
  flat := L.flat
  pure := L.pure
  horizontal x := by
    obtain ⟨A⟩ := hs.2.exists_local_plot x
    have hi : M.point (A.g 0) ∈ L.e.U (M.point x) := by rw [A.center]; exact L.e.covers _
    exact ⟨_, A, L.valid.horizontal (L.e.marking _) (g := M.point ∘ A.g) A.plot hi⟩

theorem stalk_framed [IrreducibleSpace X] (hs : M.Smooth) (E : StalkVariation M r) :
    (framed E).stalk hs = E := rfl

theorem exists_framed (D : FilteredLattice S.plotSpace) :
    IsVariation D ↔ ∃ (r : ℕ) (L : Framed S.plotSpace r), L.D = D := by
  revert D
  rw [S.presentation.plotSpace_eq]
  intro D
  constructor
  · intro h
    obtain ⟨r, E, he⟩ := (isVariation_iff S.presentation.obj.smooth D).mp h
    exact ⟨r, framed E, he⟩
  rintro ⟨r, L, rfl⟩
  exact L.valid

namespace Framed

def transport (L : Framed T r) (h : T = U) : Framed U r := h ▸ L

theorem transport_back (L : Framed T r) (h : T = U) :
    (L.transport h).transport h.symm = L := by cases h; rfl

def realize (L : Framed S.plotSpace r) (P : S.Presentation) : StalkVariation P.M r :=
  (L.transport P.plotSpace_eq).stalk P.obj.smooth

theorem realize_surjective (P : S.Presentation) :
    Surjective (fun L : Framed S.plotSpace r => L.realize P) := by
  intro E
  refine ⟨(framed E).transport P.plotSpace_eq.symm, ?_⟩
  simp only [realize, transport_back, stalk_framed]

private def Splitting (L : Framed T r) (H : T.space → T.space → Mat r) : Prop :=
  ∀ i x, x ∈ L.e.U i → Polarized L.D.weight L.label (L.Q i) (H i x) ∧
    ∀ p, step L.label (H i x) p = L.e.chartStep L.D.F i x p

private theorem split_exists (L : Framed T r) : ∃ H, Splitting L H := by
  classical
  refine ⟨fun i x => if h : x ∈ L.e.U i then (L.pure i x h).choose else 0, ?_⟩
  intro i x hi
  simpa only [dif_pos hi] using (L.pure i x hi).choose_spec

/-- Data in a period atlas that are independent of the projective embedding. -/
private structure Entries (X : Type) (r : ℕ) where
  weight : ℤ
  label : Fin r → ℤ
  patch : X → Set X
  change : X → X → X → Matrix (Fin r) (Fin r) ℤ
  Q : X → Matrix (Fin r) (Fin r) ℚ
  H : X → X → Mat r

private def entries (L : Framed T r) : Entries T.space r :=
  ⟨L.D.weight, L.label, fun x => L.e.U x, L.e.change, L.Q, L.split_exists.choose⟩

private def raw (V : Variation M r) : Entries X r :=
  ⟨V.weight, V.label, V.patch, V.change, V.Q, V.H⟩

private theorem raw_injective : Injective (raw (M := M) (r := r)) := by
  intro V W h
  cases V
  cases W
  cases h
  rfl

private theorem transport_entries {Y : Type} {t u : TopologicalSpace Y}
    {f g : ∀ {d : ℕ}, (Vec d → Y) → Prop} (h : t = u) (k : @f = @g)
    (L : Framed (spaceOn Y t @f) r) :
    (L.transport (congrArg₂ (spaceOn Y) h k)).entries = L.entries := by
  cases h
  cases k
  rfl

private theorem raw_realize (L : Framed S.plotSpace r) (P : S.Presentation) :
    raw (L.realize P).atlas = L.entries :=
  transport_entries P.pointsTopology_eq P.plots_eq L

/-- The identity change of projective embedding preserves the marked
period atlas, with all its transition matrices. -/
theorem realize_pullback (L : Framed S.plotSpace r) (P Q : S.Presentation) :
    (L.realize P).atlas = (L.realize Q).atlas.pullback (P.iso Q).regular := by
  apply raw_injective
  exact (L.raw_realize P).trans (L.raw_realize Q).symm

end Framed

end
end ZilberPink.Coordinates.PureVariations

/-!
## A level acting on the reference stalk

Compare levels in different integral markings by the transformations
they induce on the complexified stalk. The polarizations may differ.
-/

namespace ZilberPink.Coordinates.PureVariations
open CategoryTheory LatticeSheaf Set Function
open scoped TensorProduct
noncomputable section
variable {T : PlotSpace} {r s : ℕ}

private def operator {U : Type} (e : U ≃ Vec r) (g : RationalChange r) : U → U :=
  fun v => e.symm (g.l.mulVec (e v))

private theorem operator_injective {U : Type} (e : U ≃ Vec r) : Function.Injective (operator e) := by
  intro g h he
  apply RationalChange.eq_of_left_eq
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  exact e.symm.injective (congrFun he v)

/-- The level as a set of transformations on the unmarked complex stalk. -/
def Framed.action (L : Framed T r) (z : T.space) (Γ : Subgroup (RationalChange r)) :
    Set (ComplexStalk L.D.lattice.presheaf z → ComplexStalk L.D.lattice.presheaf z) :=
  operator ((L.e.marking z).complexCoordinates (L.e.covers z)).toEquiv '' (Γ : Set _)

theorem Framed.action_injective (L : Framed T r) (z : T.space) : Function.Injective (L.action z) := by
  let e := ((L.e.marking z).complexCoordinates (L.e.covers z)).toEquiv
  intro Γ Δ h
  ext g
  have he := Set.ext_iff.mp h (operator e g)
  change operator e g ∈ operator e '' (Γ : Set _) ↔ operator e g ∈ operator e '' (Δ : Set _) at he
  simpa only [(operator_injective e).mem_set_image] using he

private theorem conjugate_action {U : Type} (e f : U ≃ Vec r) (k : RationalChange r)
    (h : ∀ v, k.l.mulVec (e v) = f v) (Γ : Subgroup (RationalChange r)) :
    operator e '' (Γ : Set _) = operator f '' (k.conjugateGroup Γ : Set _) := by
  have ht (g : RationalChange r) : operator e g = operator f (k * g * k⁻¹) := by
    funext v
    apply f.injective
    change f (e.symm (g.l.mulVec (e v))) = f (f.symm ((k * g * k⁻¹).l.mulVec (f v)))
    rw [f.apply_symm_apply, ← h, e.apply_symm_apply, ← h v, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, ← RationalChange.mul_l, ← RationalChange.mul_l, mul_assoc, inv_mul_cancel, mul_one]
  apply Subset.antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, (k.conj_mem_conjugateGroup Γ g).mpr hg, (ht g).symm⟩
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  exact ⟨g, hg, ht g⟩

private theorem complexIso_self {A : TopCat.{0}} (S : A.Sheaf AddCommGrpCat.{0})
    (x : A) (v : ComplexStalk S.presheaf x) : complexIso (Iso.refl S) x v = v := by
  induction v using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add v w hv hw => rw [map_add, hv, hw]
  | tmul z a =>
    change z ⊗ₜ[ℤ] ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (𝟙 S.presheaf) a) = _
    simp
    rfl

/-- The proper period map and the two atypicality tests at a connected
neat integral level of finite index in the integral generic group. -/
def ProperFamily (B : ModelObj) {r : ℕ} (V : Variation B.M r) (z : B.X)
    (Γ : Subgroup (RationalChange r)) (C : Set (Subvariety B.X)) : Prop :=
  ∃ hg : V.monodromyGroup z ≤ Γ,
    Γ ≤ V.integralIdentityGroup B.smooth z ∧ Γ.relIndex (V.integralGenericGroup B.smooth z) ≠ 0 ∧
    NeatLevel Γ ∧ IsProperMap (V.hodgePeriodMap hg B.smooth) ∧ BKU.atypical V hg = C

/-- For the same filtered lattice, keep the action on its reference
stalk fixed. All the level and properness conditions transfer, and
the family of atypical subvarieties is unchanged. -/
theorem transfer_family {B : ModelObj} (L : Framed (modelSpace B.M) r)
    (K : Framed (modelSpace B.M) s) (h : L.D = K.D) {z : B.X}
    {Γ : Subgroup (RationalChange r)} {C : Set (Subvariety B.X)}
    (hΓ : ProperFamily B (L.stalk B.smooth).atlas z Γ C) :
    ∃ Δ : Subgroup (RationalChange s), HEq (L.action (B.M.point z) Γ) (K.action (B.M.point z) Δ) ∧
      ProperFamily B (K.stalk B.smooth).atlas z Δ C := by
  rcases K with ⟨D, hv, e, a, Q, b, hb, hp⟩
  change L.D = D at h
  subst D
  let x := B.M.point z
  have hr : s = r := (marking_rank (e.marking x) (e.covers x)).symm.trans
    (marking_rank (L.e.marking x) (L.e.covers x))
  subst s
  let K : Framed (modelSpace B.M) r := ⟨L.D, hv, e, a, Q, b, hb, hp⟩
  let A := L.stalk B.smooth
  let E := K.stalk B.smooth
  let I : A.lattice ≅ E.lattice := Iso.refl L.D.lattice
  have hi (y : B.M.analyticBase) (v : ComplexStalk L.D.lattice.presheaf y) :
      complexIso I y v = v := complexIso_self L.D.lattice y v
  have hf (y : B.M.analyticBase) (p : ℤ) :
      complexIso I y '' (A.F y p : Set _) = (E.F y p : Set _) := by
    rw [show (complexIso I y : _ → _) = id from funext (hi y)]
    exact image_id (L.D.F y p : Set (ComplexStalk L.D.lattice.presheaf y))
  let k := (A.flatFlagIso E I rfl hf).e z
  obtain ⟨hg, hI, hindex, hn, hproper, hC⟩ := hΓ
  obtain ⟨hg', hI', hindex', hn', hprop, heq⟩ := A.bku_of_iso E I rfl hf hg hI hindex hn
  refine ⟨k.conjugateGroup Γ, ?_, hg', hI', hindex', hn', hprop.mp hproper, heq.symm.trans hC⟩
  apply heq_of_eq
  apply conjugate_action
  intro v
  exact (A.flatFlagIso_apply E I rfl hf z v).trans (congrArg _ (hi x v))

end
end ZilberPink.Coordinates.PureVariations
