import ZilberPink.ComplexPaths
import ZilberPink.ProjectivePaths
import ZilberPink.TransportForm

/-!
# Lattices invariant under monodromy in a reference marking

Shrink each patch to the path component of its center. The
transition on an overlap is then realized by a path between
the centers. After transport to a common reference point,
every such transition comes from a based loop.
-/

namespace ZilberPink.Coordinates.Variation

open Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
  {i j k x : X}

@[simp] theorem transition_self (hi : x ∈ V.patch i) : V.transition hi hi = 1 := by
  apply RationalChange.eq_of_left_eq
  simp [transition, V.id_change _ _ hi]

theorem transition_mul (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) (hk : x ∈ V.patch k) :
    V.transition hi hj * V.transition hj hk = V.transition hi hk := by
  apply RationalChange.eq_of_left_eq
  change (V.change _ _ _).map (Int.castRingHom ℂ) * (V.change _ _ _).map _ = _
  rw [← Matrix.map_mul, V.cocycle _ _ _ _ hi hj hk]
  rfl

@[simp] theorem transportChange_refl (x : M.Points) : V.transportChange (.refl x) = 1 :=
  RationalChange.eq_of_left_eq (V.transportChange_refl_l x)

theorem transportChange_symm {x y : M.Points} (γ : Path x y) :
    V.transportChange γ.symm = (V.transportChange γ)⁻¹ :=
  RationalChange.eq_of_left_eq (V.transportChange_symm_l γ)

theorem transportChange_trans_mul {x y z : M.Points} (γ : Path x y) (η : Path y z) :
    V.transportChange (γ.trans η) = V.transportChange η * V.transportChange γ :=
  V.transportChange_trans γ η

/-- The path component of the center in its original marking. -/
def connectedPatch (i : X) : Set X :=
  M.point ⁻¹' pathComponentIn (M.value ⁻¹' V.patch i) (M.point i)

theorem connectedPatch_subset (i : X) : V.connectedPatch i ⊆ V.patch i := by
  intro x h
  change M.point x ∈ M.value ⁻¹' V.patch i
  exact JoinedIn.target_mem h

theorem mem_connectedPatch (i : X) : i ∈ V.connectedPatch i :=
  JoinedIn.refl (V.covers i)

theorem isPathConnected_connectedPatch (i : X) : IsPathConnected (M.value ⁻¹' V.connectedPatch i) :=
  isPathConnected_pathComponentIn (V.covers i)

theorem open_connectedPatch [IrreducibleSpace X] (hs : M.Smooth) (i x : X) (hx : x ∈ V.connectedPatch i) :
    M.Near x (fun y => y ∈ V.connectedPatch i) := by
  haveI := hs.2.locPathConnected_points
  have ho : IsOpen (M.value ⁻¹' V.patch i) := (M.isOpen_points_iff _).mpr (V.openPatch i)
  exact (M.isOpen_points_iff _).mp (ho.pathComponentIn (M.point i)) x hx

theorem exists_transition_path (hi : x ∈ V.connectedPatch i) (hj : x ∈ V.connectedPatch j) :
    ∃ γ : Path (M.point j) (M.point i),
      V.transportChange γ = V.transition (V.connectedPatch_subset i hi) (V.connectedPatch_subset j hj) := by
  have hj' := hj
  obtain ⟨γ, hγ⟩ := hj'
  obtain ⟨η, hη⟩ := JoinedIn.symm hi
  have h₁ := V.transportChange_in γ hγ (V.covers j) (V.connectedPatch_subset j hj)
  have h₂ := V.transportChange_in η hη (V.connectedPatch_subset i hi) (V.covers i)
  refine ⟨γ.trans η, ?_⟩
  rw [V.transportChange_trans_mul, h₁, h₂]
  change (V.transition (V.covers i) (V.covers i) * V.transition (V.connectedPatch_subset i hi) (V.covers x)) *
    (V.transition (V.covers x) (V.connectedPatch_subset j hj) * V.transition (V.covers j) (V.covers j)) = _
  rw [transition_self, transition_self, one_mul, mul_one, transition_mul]

/-- A new lattice in the reference fiber given by the inverse
image of the standard lattice under `e`. The reference pairing
is expressed in the original marking. -/
structure ReferenceLattice (z : X) where
  e : RationalChange r
  Q : Matrix (Fin r) (Fin r) ℚ
  integral : ∀ t ∈ V.monodromyGroup z, (e * t * e⁻¹).integral
  isometry : ∀ t ∈ V.monodromyGroup z, ∀ v u, pairing Q (t.l.mulVec v) (t.l.mulVec u) = pairing Q v u
  polarized : ∀ {x : X} (γ : Path (M.point x) (M.point z)),
    Polarized V.weight V.label Q (V.transportedFrame γ).val

/-- Keep the original polarization and change only the lattice. -/
noncomputable def referenceLattice (z : X) (e : RationalChange r)
    (h : ∀ t ∈ V.monodromyGroup z, (e * t * e⁻¹).integral) : V.ReferenceLattice z where
  e := e
  Q := V.Q z
  integral := h
  isometry := by rintro _ ⟨γ, rfl⟩; exact V.transportChange_isometry γ
  polarized := V.polarized_transportedFrame

variable [IrreducibleSpace X]

noncomputable def referenceTransport (z x : X) : RationalChange r := by
  classical
  haveI := M.pathConnected_points
  exact if x = z then 1 else V.transportChange (PathConnectedSpace.somePath (M.point x) (M.point z))

@[simp] theorem referenceTransport_self (z : X) : V.referenceTransport z z = 1 := by
  simp [referenceTransport]

theorem exists_referenceTransport (z x : X) :
    ∃ γ : Path (M.point x) (M.point z), V.transportChange γ = V.referenceTransport z x := by
  by_cases h : x = z
  · subst x
    exact ⟨.refl _, by simp⟩
  · haveI := M.pathConnected_points
    exact ⟨PathConnectedSpace.somePath _ _, by simp [referenceTransport, h]⟩

theorem reference_loop (z : X) (γ : Path (M.point j) (M.point i)) :
    V.referenceTransport z i * V.transportChange γ * (V.referenceTransport z j)⁻¹ ∈ V.monodromyGroup z := by
  obtain ⟨α, hα⟩ := V.exists_referenceTransport z i
  obtain ⟨β, hβ⟩ := V.exists_referenceTransport z j
  exact ⟨β.symm.trans (γ.trans α), by rw [transportChange_trans_mul, transportChange_trans_mul,
    transportChange_symm, hα, hβ]⟩

namespace ReferenceLattice

variable {V} {z : X} (D : V.ReferenceLattice z)

/-- The fixed rational change on the subpatch indexed by `i`. -/
noncomputable def marking (i : X) : RationalChange r := D.e * V.referenceTransport z i

@[simp] theorem marking_self : D.marking z = D.e := by simp [marking]

theorem overlap (hi : x ∈ V.connectedPatch i) (hj : x ∈ V.connectedPatch j) :
    ∃ t ∈ V.monodromyGroup z,
      D.marking i * V.transition (V.connectedPatch_subset i hi) (V.connectedPatch_subset j hj) *
        (D.marking j)⁻¹ = D.e * t * D.e⁻¹ := by
  obtain ⟨γ, hγ⟩ := V.exists_transition_path hi hj
  exact ⟨_, V.reference_loop z γ, by rw [hγ]; simp only [marking, mul_inv_rev, mul_assoc]⟩

theorem polarized_marking (hi : x ∈ V.connectedPatch i) :
    Polarized V.weight V.label (D.e.pushPairing D.Q) ((D.marking i).l * V.H i x) := by
  obtain ⟨γ, hγ⟩ := V.exists_transition_path hi (V.mem_connectedPatch x)
  obtain ⟨η, hη⟩ := V.exists_referenceTransport z i
  have hp := D.e.polarized_pushPairing (D.polarized (γ.trans η))
  apply hp.of_piece_eq
  · rw [Matrix.det_mul]
    exact mul_ne_zero (D.marking i).det_left_ne_zero (V.polarized i x (V.connectedPatch_subset i hi)).basis
  · intro p
    change piece V.label ((D.marking i).l * V.H i x) p =
      piece V.label (D.e.l * ((V.transportChange (γ.trans η)).l * V.H x x)) p
    rw [transportChange_trans_mul, hη, hγ, RationalChange.mul_l, mul_assoc, ← mul_assoc D.e.l]
    let c := V.transition (V.connectedPatch_subset i hi) (V.covers x)
    have he : piece V.label (c.l * V.H x x) p = piece V.label (V.H i x) p :=
      (columnSpace_mul _ _ _).trans (V.compatibility i x x (V.connectedPatch_subset i hi) (V.covers x) p)
    exact (columnSpace_mul _ _ _).trans
      ((congrArg ((D.marking i).l.mulVec '' ·) he.symm).trans (columnSpace_mul _ _ _).symm)

end ReferenceLattice
end ZilberPink.Coordinates.Variation
