import ZilberPink.GlobalCounts.Gap
import ZilberPink.BKUSpecialMaximal
import ZilberPink.FlagJets.Generic
import ZilberPink.Isolation.Sections

/-!
# Transporting a separating projector on an irreducible member

A certificate at a generic mark extends with the same rank cap
and denominator to every point of the member. The Lie space
need not contain the center of the generic Mumford–Tate group.
-/

namespace ZilberPink.Coordinates.GradingProjector
open Matrix Set EndHodge RationalAdvance
open private grade_intertwines from ZilberPink.FlagJets.Generic
noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {F H : Mat r}
    {N : ℕ} {s : ℤ}

theorem LieWitness.in_orbit (A : LieWitness w a Q F N s) (hF : Polarized w a Q F)
    (hH : Polarized w a Q H) (ho : H ∈ orbitFrames a (realIdentityGroup (normalizer A.L)) F) :
    Nonempty (LieWitness w a Q H N s) := by
  obtain ⟨_, T, hT, hf⟩ := ho
  obtain ⟨ht, hr⟩ := JoinedIn.target_mem hT
  have hg : grade w a H ∈ A.L := by
    have he := grade_intertwines hF hH hr (fun p => (columnSpace_mul _ _ _).symm.trans (hf p).symm)
    have hh := ht.2 _ A.contains
    rwa [← he, mul_assoc, T.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ht.1), mul_one] at hh
  let G := rational_normalizer A.rational
  have hL : A.L ≤ lieSpace G := fun _ hx => lie_normalizer_iff.mpr (A.closed _ hx)
  have hk : Filtered.rank (parabolicSpace a H) A.L ≤ s := calc
    _ ≤ Filtered.rank (parabolicSpace a H) (lieSpace G) := Filtered.rank_mono _ hL
    _ = Filtered.rank (parabolicSpace a F) (lieSpace G) :=
      G.rank_eq_on_orbitFrames hF.basis ⟨hH.basis, T, ht, hf⟩
    _ ≤ Filtered.rank (parabolicSpace a F) A.L := GradeProjection.rank_le_of_normalizes hF.basis
      A.contains A.closed (fun _ hx => lie_normalizer_iff.mp hx)
    _ ≤ s := A.rank_le
  exact ⟨A.L, A.P, A.rational, A.closed, hg, hk, A.clears⟩

variable {B : ModelObj} {V : Variation B.M r} {Z : Subvariety B.X} {z x : B.X}

/-- A generic mark means maximal point group dimension. There is
no genericity assumption on the mark receiving the certificate. -/
theorem Cert.of_generic (hc : Cert V z N s) (hz : z ∈ (Z : Set B.X))
    (hm : V.dimPointLie z = V.data.g Z) (hx : x ∈ (Z : Set B.X)) : Cert V x N s := by
  obtain ⟨A⟩ := hc.witness
  let G := normalizer A.L
  have hG : RationalGroup G := rational_normalizer A.rational
  have hb := V.polarized z z (V.covers z)
  have ht : hodgeTorus V.weight V.label (V.H z z) ⊆ G := (torus_le_pointGroup _ _ _).trans
    (GradingLie.point_normalizes hb.basis A.rational A.closed A.contains)
  let Γ := V.monodromyGroup z
  have hi : ∀ e ∈ Γ, e.integral := by
    rintro _ ⟨γ, rfl⟩
    exact V.transportChange_integral γ
  have hQ : ∀ e ∈ Γ, ∀ u v, pairing (V.Q z) (e.l.mulVec u) (e.l.mulVec v) = pairing (V.Q z) u v := by
    rintro _ ⟨γ, rfl⟩
    exact V.transportChange_isometry γ
  have ha : z ∈ V.periodSubdomain (show V.monodromyGroup z ≤ Γ from le_rfl) G (V.H z z) := by
    apply (V.mem_periodSubdomain_iff le_rfl hQ (.refl _) (V.mem_connectedPatch z)).mpr
    refine ⟨1, Γ.one_mem, ?_⟩
    rw [one_mul, V.transportChange_refl_l, one_mul]
    exact hG.mem_real_orbit_self hb.basis
  have h := V.subset_periodSubdomain_of_generic le_rfl hQ hi hG hb ht B.smooth
    ((V.genericByPaths_iff_smooth B.smooth).mpr ⟨hz, hm⟩) ha hx
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
  obtain ⟨e, he, h⟩ := (V.mem_periodSubdomain_iff le_rfl hQ γ (V.mem_connectedPatch x)).mp h
  let T := e * V.transportChange γ
  have hi' : T.integral := RationalChange.integral_comp (hi _ he) (V.transportChange_integral γ)
  have hp := V.isometry_of_level_path hQ γ he
  have hF := V.polarized x x (V.covers x)
  have hH := hF.of_rational_isometry hb T hp
  obtain ⟨W⟩ := A.in_orbit hb hH h
  obtain ⟨W', _⟩ := W.marked T.reverse ⟨hi'.2, hi'.1⟩ hH hF (by
    intro u v
    rw [← hp]
    change pairing _ (T.l.mulVec (T.v.mulVec u)) (T.l.mulVec (T.v.mulVec v)) = _
    rw [mulVec_mulVec, mulVec_mulVec, T.lv, one_mulVec, one_mulVec])
    (fun p => T.reverse_image (columnSpace_mul _ _ _).symm)
  exact ⟨_, W'.P, W'.rational, W'.closed, W'.contains, W'.rank_le, W'.clears⟩

/-- The dimension of the member is restored because the defect test
will be applied on a complementary section. -/
def MemberBound (V : Variation B.M r) (D : Set B.X) (Z : Subvariety B.X) (N : ℕ) : Prop :=
  ∃ z ∈ (Z : Set B.X), V.dimPointLie z = V.data.g Z ∧ ∃ s : ℤ, Cert V z N s ∧
    ∀ T ∈ inside D, Z < T → s < V.data.e T + sdim Z

/-- Least clearing cost for a separating certificate, used on optima only. -/
def memberCost (V : Variation B.M r) (D : Set B.X) (Z : Subvariety B.X) : ℕ :=
  sInf {N | MemberBound V D Z N}

variable {D D' : Set B.X}

theorem MemberBound.cost (h : MemberBound V D Z N) : memberCost V D Z ≤ N := Nat.sInf_le h

theorem MemberBound.subset (h : MemberBound V D Z N) (hd : D' ⊆ D) : MemberBound V D' Z N := by
  obtain ⟨z, hz, he, s, h, hh⟩ := h
  exact ⟨z, hz, he, s, h, fun T ht => hh T (Subset.trans ht hd)⟩

theorem member_lie (h : Z ∈ optima V.data.e (inside D)) :
    MemberBound V D Z (lieDenominator V Z) := by
  obtain ⟨z, hz, he⟩ := (V.group_isGreatest Z).1
  refine ⟨z, hz, he, _, cert V hz, fun T ht hl => ?_⟩
  have := h.2 T ht hl
  rw [Variation.source_defect_sdim] at this
  omega

theorem memberCost_spec (h : Z ∈ optima V.data.e (inside D)) :
    MemberBound V D Z (memberCost V D Z) :=
  Nat.sInf_mem (show {N | MemberBound V D Z N}.Nonempty from ⟨_, member_lie h⟩)

theorem MemberBound.section_bound {Y T : Subvariety B.X}
    (h : MemberBound V (Y : Set B.X) Z N) (ht : RankSections.Section V Y Z T x) :
    SeparatingBound V T x N := by
  obtain ⟨z, hz, hm, s, hc, hd⟩ := h
  refine ⟨s, hc.of_generic hz hm ht.cut.mem_member, fun U hu hl => ?_⟩
  obtain ⟨R, hr, hlt, he, hi⟩ := ht.control_strict hu hl
  have := hd R hr.1 hlt
  rw [Variation.source_defect_sdim] at this ⊢
  omega

end
end ZilberPink.Coordinates.GradingProjector
