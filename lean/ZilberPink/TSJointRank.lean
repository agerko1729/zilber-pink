import ZilberPink.TSJoint
import ZilberPink.TSSubquotient
import ZilberPink.TRRegularExtension

/-!
# Orbit dimensions under joint tensor representations

A representation of the source joint group producing the
operators of a target list cannot increase orbit dimension.
This also bounds the rank when the target is adjoined to
the original list.
-/

namespace ZilberPink.Coordinates.JointFrame

open Set

variable {r s t u v e : ℕ} (J : JointFrame r u) (K : JointFrame s v)

/-- A group representation at this point. -/
def Represents : Prop :=
  ∃ φ : Mat r → Mat s, RegularHom (torusHull J.torus) φ ∧ ∀ z ≠ 0, φ (J.torus z) = K.torus z

theorem represents_self : J.Represents J :=
  ⟨id, (TensorExpr.standard (r := r)).regularHom (rational_torusHull J.torus_ne), fun _ _ => rfl⟩

theorem represents_of_tensor (T : TensorExpr r t) (P : RationalSubquotient t s)
    (h : ∀ z ≠ 0, P.Intertwines (T.action (J.torus z)) (K.torus z)) : J.Represents K :=
  ⟨P.induced ∘ T.action, (P.regularHom J.torus_ne (T.regularHom (rational_torusHull J.torus_ne)) h).1,
    fun z hz => P.induced_eq (h z hz)⟩

variable {J K} {L : JointFrame t e}

theorem Represents.plus (h : J.Represents K) (k : J.Represents L) : J.Represents (K.plus L) := by
  obtain ⟨φ, h, ht⟩ := h
  obtain ⟨ψ, k, kt⟩ := k
  exact ⟨_, h.sumMatrix k, fun z hz => congrArg₂ HodgeSum.block (ht z hz) (kt z hz)⟩

theorem Represents.orbit_le (h : J.Represents K) : K.orbitRank ≤ J.orbitRank := by
  obtain ⟨φ, h, ht⟩ := h
  have he := h.frameClosure_image_torusHull J.torus_ne ht
  have hm : MapsTo φ (torusHull J.torus) (torusHull K.torus) := by
    intro A hA
    rw [← he]
    exact ⟨h.det_ne (rational_torusHull J.torus_ne) hA, MatrixWords.subset_affine _ ⟨A, hA, rfl⟩⟩
  have hk := K.regularHom K.hull_le
  obtain ⟨F, hf⟩ := RegularHom.exists_composite h.regular hk.regular
  obtain ⟨hr, hh⟩ := hf (rational_torusHull J.torus_ne) h hk hm
  rw [← K.endOrbitRank]
  apply J.pure_orbit_le hr K.endBasis_ne
  intro z hz
  rw [hh (mem_torusHull _ hz), Function.comp_apply, ht z hz, K.action_torus z hz]

end ZilberPink.Coordinates.JointFrame
