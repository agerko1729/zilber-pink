import ZilberPink.MTDirectQuotient
import ZilberPink.MXBlock
import ZilberPink.FFShift

/-!
# An independent summand in a joint point group

If the joint point Lie space contains the entire right axis,
forgetting that summand loses exactly its orbit rank. The axis
condition concerns the joint group and does not follow from
constancy of the summand alone.
-/

namespace ZilberPink.Coordinates

open Set

variable {r s : ℕ}

namespace HodgeSum

theorem eq_block_of_respects {T : Mat (r + s)}
    (hL : (projLeft r s).Respects T) (hR : (projRight r s).Respects T) :
    T = block ((projLeft r s).l T) ((projRight r s).l T) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply ext_vec
  · rw [left_mulVec]
    have h := congrArg (fun A : Matrix (Fin r) (Fin (r + s)) ℂ => A.mulVec v) hL
    dsimp only at h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, projLeft, MTQuotient.byIndex_mulVec,
      MTQuotient.byIndex_mulVec] at h
    exact h
  · rw [right_mulVec]
    have h := congrArg (fun A : Matrix (Fin s) (Fin (r + s)) ℂ => A.mulVec v) hR
    dsimp only at h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, projRight, MTQuotient.byIndex_mulVec,
      MTQuotient.byIndex_mulVec] at h
    exact h

theorem block_right_parabolic (a : Fin r → ℤ) (b : Fin s → ℤ) (A : Mat r) (B T : Mat s) :
    block 0 T ∈ parabolicSpace (Fin.append a b) (block A B) ↔ T ∈ parabolicSpace b B := by
  exact (block_mem_parabolic a b A 0 B T).trans ⟨And.right, fun h => ⟨(parabolicSpace a A).zero_mem, h⟩⟩

end HodgeSum

namespace Variation

open HodgeSum

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) (hw : V.weight = W.weight)

theorem directSum_lie_block (x : X) {T : Mat (r + s)} (ht : T ∈ (V.directSum W hw).pointLieSpace x) :
    T = block ((projLeft r s).l T) ((projRight r s).l T) := by
  let U := V.directSum W hw
  have h := U.covers x
  have hb := (U.polarized x x h).basis
  exact eq_block_of_respects ((V.directSum_compatible_left W hw h).respects_lie hb ht)
    ((V.directSum_compatible_right W hw h).respects_lie hb ht)

/-- The part of the right Lie algebra which can act while fixing
the entire left summand. -/
noncomputable def rightAxis (x : X) : Submodule ℂ (Mat s) :=
  ((V.directSum W hw).pointLieSpace x ⊓ (projLeft r s).l.ker).map (projRight r s).l

theorem mem_rightAxis (x : X) (T : Mat s) :
    T ∈ V.rightAxis W hw x ↔ block 0 T ∈ (V.directSum W hw).pointLieSpace x := by
  constructor
  · rintro ⟨B, ⟨hb, hl⟩, hr⟩
    rw [V.directSum_lie_block W hw x hb, show (projLeft r s).l B = 0 from hl, hr] at hb
    exact hb
  · intro h
    exact ⟨_, ⟨h, (projLeft r s).l_eq (project_left 0 T)⟩, (projRight r s).l_eq (project_right 0 T)⟩

theorem rightAxis_le (x : X) : V.rightAxis W hw x ≤ W.pointLieSpace x := by
  let U := V.directSum W hw
  have hp : U.ChartQuotient W x x (projRight r s) x :=
    ⟨U.covers x, W.covers x, V.directSum_compatible_right W hw (U.covers x)⟩
  obtain ⟨_, _, he, _⟩ := hp.projection hw
  exact (Submodule.map_mono inf_le_left).trans_eq he

/-- No independence is required for the formula with the
actual axis in the joint Lie algebra. -/
theorem directSum_point_increment (x : X) :
    (V.directSum W hw).pointOrbitRank x - V.pointOrbitRank x =
      Filtered.rank (parabolicSpace W.label (W.H x x)) (V.rightAxis W hw x) := by
  let U := V.directSum W hw
  let F := parabolicSpace U.label (U.H x x)
  let D := parabolicSpace W.label (W.H x x)
  let R := (projRight r s).l
  let K := U.pointLieSpace x ⊓ (projLeft r s).l.ker
  have hp : U.ChartQuotient V x x (projLeft r s) x :=
    ⟨U.covers x, V.covers x, V.directSum_compatible_left W hw (U.covers x)⟩
  have he (T : Mat (r + s)) (ht : T ∈ K) : T ∈ F ↔ R T ∈ D := by
    have hb := V.directSum_lie_block W hw x ht.1
    rw [show (projLeft r s).l T = 0 from ht.2] at hb
    exact (iff_of_eq (congrArg (· ∈ F) hb)).trans (block_right_parabolic _ _ _ _ _)
  have hi : Filtered.Strict R F D K := by
    apply le_antisymm
    · rintro _ ⟨T, ⟨ht, hf⟩, rfl⟩
      exact ⟨⟨_, ht, rfl⟩, (he T ht).mp hf⟩
    · rintro _ ⟨⟨T, ht, rfl⟩, hf⟩
      exact ⟨_, ⟨ht, (he T ht).mpr hf⟩, rfl⟩
  refine ((hp.projection rfl).increment (U.covers x)).trans (hi.rank_eq_image ?_)
  rintro T ⟨ht, h₀⟩
  exact (he T ht).mpr ((show R T = 0 from h₀).symm ▸ D.zero_mem)

variable [IrreducibleSpace X]

theorem directSum_orbit_of_axis (hs : M.Smooth) (Z : Subvariety X)
    (h : ∀ x ∈ (Z : Set X), ∀ T ∈ W.pointLieSpace x, block 0 T ∈ (V.directSum W hw).pointLieSpace x) :
    (V.directSum W hw).data.a Z = V.data.a Z + W.data.a Z := by
  obtain ⟨x, hx, hm⟩ := ((V.directSum W hw).domain_isGreatest Z).1
  have hl := (V.directSum_quotient_left W hw).max_of_max hs hx hm
  have hr := (V.directSum_quotient_right W hw).max_of_max hs hx hm
  have he : V.rightAxis W hw x = W.pointLieSpace x := le_antisymm (V.rightAxis_le W hw x)
    (fun T ht => (V.mem_rightAxis W hw x T).mpr (h x hx T ht))
  have hf := V.directSum_point_increment W hw x
  rw [he, hm, hl] at hf
  change _ = W.pointOrbitRank x at hf
  omega

/-- The contribution of an independent constant summand is
the dimension of its own orbit, even for a singular base. -/
theorem directSum_constant_shift {b : Fin s → ℤ} {Q : Matrix (Fin s) (Fin s) ℚ} {B : Mat s}
    (hB : Polarized V.weight b Q B)
    (h : ∀ x, ∀ T ∈ lie (pointGroup V.weight b B),
      block 0 T ∈ (V.directSum (constantVariation M V.weight b Q B hB) rfl).pointLieSpace x)
    (Z : Subvariety X) :
    (V.directSum (constantVariation M V.weight b Q B hB) rfl).data.a Z =
      V.data.a Z + Filtered.rank (parabolicSpace b B) (lieSpace (rational_pointGroup V.weight b B hB.basis)) := by
  let C := constantVariation M V.weight b Q B hB
  apply orbit_shift_of_points _ Z
  intro x
  have he : V.rightAxis C rfl x = C.pointLieSpace x := le_antisymm (V.rightAxis_le C rfl x)
    (fun T ht => (V.mem_rightAxis C rfl x T).mpr (h x T ht))
  have hf := V.directSum_point_increment C rfl x
  rw [he] at hf
  exact hf

end Variation
end ZilberPink.Coordinates
