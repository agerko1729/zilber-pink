import ZilberPink.FMArc
import ZilberPink.ReferenceLattice
import ZilberPink.PathFlags
import ZilberPink.ComplexTopology

/-!
# Hodge layers transported to one fiber

Over a compact smooth base and with finite monodromy, the
union of the transported layers of any given index is
closed. Locally only finitely many transports are needed.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter FiniteMonodromy
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x y z : X}

/-- All vectors in one Hodge layer after transport to the
reference fiber along arbitrary paths. -/
def transportedLayer (z : X) (p : ℤ) : Set (Vec r) :=
  {v | ∃ (x : X) (γ : Path (M.point x) (M.point z)), v ∈ piece V.label (V.transportedFrame γ).val p}

theorem transportedLayer_smul {p : ℤ} {u : Vec r} (h : u ∈ V.transportedLayer z p) (c : ℂ) :
    c • u ∈ V.transportedLayer z p := by
  obtain ⟨x, γ, hu⟩ := h
  exact ⟨x, γ, columns_smul hu c⟩

theorem transportedLayer_positive {p : ℤ} {u : Vec r} (h : u ∈ V.transportedLayer z p) (hu : u ≠ 0) :
    0 < energy V.weight p (V.Q z) u := by
  obtain ⟨x, γ, h⟩ := h
  exact (V.polarized_transportedFrame γ).positive _ _ h hu

theorem transported_piece_of_transition (hy : y ∈ V.patch x)
    (γ : Path (M.point x) (M.point z)) (η : Path (M.point y) (M.point z))
    (he : V.transportChange η = V.transportChange γ * V.transition hy (V.covers y)) (p : ℤ) :
    piece V.label (V.transportedFrame η).val p = piece V.label ((V.transportChange γ).l * V.H x y) p := by
  change piece V.label ((V.transportChange η).l * V.H y y) p = _
  rw [he, show (V.transportChange γ * V.transition hy (V.covers y)).l =
    (V.transportChange γ).l * (V.transition hy (V.covers y)).l from rfl, mul_assoc]
  unfold piece
  rw [columnSpace_mul, columnSpace_mul, columnSpace_mul]
  exact congrArg ((V.transportChange γ).l.mulVec '' ·) (V.compatibility x y y hy (V.covers y) p)

theorem realizes_transported_pieces (hy : y ∈ V.connectedPatch x) (γ : Path (M.point x) (M.point z)) :
    ∃ η : Path (M.point y) (M.point z), ∀ p,
      piece V.label (V.transportedFrame η).val p = piece V.label ((V.transportChange γ).l * V.H x y) p := by
  obtain ⟨δ, he⟩ := V.exists_transition_path hy (V.mem_connectedPatch y)
  exact ⟨δ.trans γ, V.transported_piece_of_transition (V.connectedPatch_subset x hy) γ (δ.trans γ)
    (by rw [V.transportChange_trans_mul, he])⟩

private theorem realizes_from_center (hy : y ∈ V.connectedPatch x) (η : Path (M.point y) (M.point z)) :
    ∃ γ : Path (M.point x) (M.point z), ∀ p,
      piece V.label (V.transportedFrame η).val p = piece V.label ((V.transportChange γ).l * V.H x y) p := by
  obtain ⟨δ, he⟩ := V.exists_transition_path hy (V.mem_connectedPatch y)
  refine ⟨δ.symm.trans η, V.transported_piece_of_transition (V.connectedPatch_subset x hy) _ η ?_⟩
  rw [V.transportChange_trans_mul, V.transportChange_symm, ← he, inv_mul_cancel_right]

theorem polarized_in_marking (γ : Path (M.point x) (M.point z)) (hy : y ∈ V.patch x) :
    Polarized V.weight V.label (V.Q z) ((V.transportChange γ).l * V.H x y) :=
  (V.polarized _ _ hy).of_rational_isometry (V.polarized _ _ (V.covers z)) _ (V.transportChange_isometry γ)

variable [IrreducibleSpace X]

theorem finite_transports_of_finite_monodromy (hΓ : (V.monodromyGroup z : Set (RationalChange r)).Finite)
    (x : X) : (range (V.transportChange : Path (M.point x) (M.point z) → RationalChange r)).Finite := by
  letI := M.pathConnected_points
  let δ := PathConnectedSpace.somePath (M.point x) (M.point z)
  apply (hΓ.image (· * V.transportChange δ)).subset
  rintro _ ⟨γ, rfl⟩
  exact ⟨_, ⟨δ.symm.trans γ, rfl⟩, by
    change V.transportChange (δ.symm.trans γ) * V.transportChange δ = V.transportChange γ
    rw [V.transportChange_trans_mul, V.transportChange_symm, inv_mul_cancel_right]⟩

end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.FiniteMonodromy

open Set Filter
open scoped Topology

variable {T : Type*} [TopologicalSpace T] {r : ℕ} {w p : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {H F : T → Mat r} {v : T → Vec r} {t : T}

theorem eventually_piece (hf : ContinuousAt F t) (hv : ContinuousAt v t)
    (he : ∀ᶠ u in 𝓝 t, (F u).det ≠ 0 ∧ ∀ q, step a (F u) q = step a (H u) q)
    (hh : ∀ᶠ u in 𝓝 t, Polarized w a Q (H u)) :
    ∀ᶠ u in 𝓝 t, v u ∈ piece a (H u) p → v t ∈ piece a (H t) p := by
  have h₀ := he.self_of_nhds
  have h := eventually_columns hf h₀.1 hv {i | p ≤ a i}
  have k := eventually_columns hf h₀.1 hv.star {i | w - p ≤ a i}
  filter_upwards [h, k, he, hh] with u h k he hH hu
  rw [hh.self_of_nhds.piece_iff_steps, ← h₀.2, ← h₀.2]
  rw [hH.piece_iff_steps, ← he.2, ← he.2] at hu
  exact ⟨h hu.1, k hu.2⟩

end ZilberPink.Coordinates.FiniteMonodromy

namespace ZilberPink.Coordinates.Variation

open Set Filter FiniteMonodromy
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x z : X}

private theorem eventually_marked_piece (hs : M.Smooth) (p : ℤ) (γ : Path (M.point x) (M.point z))
    (v : Vec r) : ∀ᶠ u : M.Points × Vec r in 𝓝 (M.point x, v),
      u.2 ∈ piece V.label ((V.transportChange γ).l * V.H x (M.value u.1)) p →
        v ∈ piece V.label (V.transportedFrame γ).val p := by
  obtain ⟨C, hc, he⟩ := V.exists_continuousAt_flagFrame hs (V.covers x)
  let A := (V.transportChange γ).l
  let F := fun u : M.Points × Vec r => A * C u.1
  let H := fun u : M.Points × Vec r => A * V.H x (M.value u.1)
  have ht : Tendsto Prod.fst (𝓝 (M.point x, v)) (𝓝 (M.point x)) := continuous_fst.tendsto _
  have hx : ContinuousAt (C ∘ Prod.fst) (M.point x, v) := hc.comp_of_eq continuousAt_fst rfl
  have hF : ContinuousAt F (M.point x, v) := continuousAt_const.mul hx
  have hp : ∀ᶠ u in 𝓝 (M.point x, v), Polarized V.weight V.label (V.Q z) (H u) := by
    have h : ∀ᶠ u in 𝓝 (M.point x), M.value u ∈ V.patch x :=
      (M.eventually_point_iff x _).mpr (V.openPatch x x (V.covers x))
    exact (ht.eventually h).mono fun _ h => V.polarized_in_marking γ h
  have hh : ∀ᶠ u in 𝓝 (M.point x, v), (F u).det ≠ 0 ∧ ∀ q, step V.label (F u) q = step V.label (H u) q := by
    filter_upwards [ht.eventually he] with u h
    refine ⟨by rw [show F u = A * C _ from rfl, Matrix.det_mul]
               exact mul_ne_zero (V.transportChange γ).det_left_ne_zero h.1, fun q => ?_⟩
    change columnSpace (A * C u.1) {i | q ≤ V.label i} = columnSpace (A * V.H x (M.value u.1)) _
    rw [columnSpace_mul, columnSpace_mul]
    exact congrArg (A.mulVec '' ·) (h.2 q)
  have h := eventually_piece (p := p) (v := Prod.snd) hF continuousAt_snd hh hp
  exact h

theorem isClosed_transportedLayer (hs : M.Smooth) (hk : M.ClassicallyCompact)
    (hΓ : (V.monodromyGroup z : Set (RationalChange r)).Finite) (p : ℤ) :
    IsClosed (V.transportedLayer z p) := by
  letI := M.compactSpace_points_iff.mpr hk
  let S := {u : M.Points × Vec r | ∃ γ : Path (M.point (M.value u.1)) (M.point z),
    u.2 ∈ piece V.label (V.transportedFrame γ).val p}
  have he : V.transportedLayer z p = Prod.snd '' S := by
    ext v
    exact ⟨fun ⟨x, γ, h⟩ => ⟨(M.point x, v), ⟨γ, h⟩, rfl⟩,
      fun ⟨u, ⟨γ, h⟩, e⟩ => ⟨M.value u.1, γ, e ▸ h⟩⟩
  rw [he]
  apply isClosedMap_snd_of_compactSpace
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨b, v⟩ hn
  let x := M.value b
  let K := (V.finite_transports_of_finite_monodromy hΓ x).toFinset
  have hf : ∀ᶠ u : M.Points × Vec r in 𝓝 (b, v), ∀ e ∈ K,
      u.2 ∉ piece V.label (e.l * V.H x (M.value u.1)) p := by
    apply (eventually_all_finset K).mpr
    intro e he
    obtain ⟨γ, rfl⟩ := (Set.Finite.mem_toFinset _).mp he
    exact (V.eventually_marked_piece hs p γ v).mono fun _ h h' => hn ⟨γ, h h'⟩
  have hu : ∀ᶠ y in 𝓝 b, M.value y ∈ V.connectedPatch x :=
    (M.eventually_point_iff x _).mpr (V.open_connectedPatch hs x x (V.mem_connectedPatch x))
  filter_upwards [hf, (continuous_fst.tendsto (b, v)).eventually hu] with u hf hu hh
  obtain ⟨η, hh⟩ := hh
  obtain ⟨γ, heq⟩ := V.realizes_from_center hu η
  exact hf (V.transportChange γ) ((Set.Finite.mem_toFinset _).mpr ⟨γ, rfl⟩) ((heq p).subset hh)

end ZilberPink.Coordinates.Variation
