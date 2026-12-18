import ZilberPink.GenericContainment
import ZilberPink.TensorDetector

/-!
# Special subvarieties as maximal irreducible closed subsets

On a base with analytic covers of its subvarieties, any maximal
point group on a subvariety can serve as reference. Specialness is
equivalent to maximality inside the transported containment locus.
If the locus is closed, these maximal subsets are its finitely many
irreducible components. Rational equations and pairing matrices give
only countably many distinct reference loci.
-/

namespace ZilberPink

open Set TopologicalSpace

/-- Maximal subvarieties in a closed input are among the finitely
many members of any finite irreducible closed decomposition. -/
theorem finite_maximalMembers_inside {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {A : Set X} (hc : IsClosed A) : (maximalMembers (inside A)).Finite := by
  classical
  obtain ⟨S, hs, hcl, hir, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  apply (hs.preimage (f := fun Z : Subvariety X => (Z : Set X)) SetLike.coe_injective.injOn).subset
  rintro Z ⟨hz, hm⟩
  have hu : (Z : Set X) ⊆ ⋃₀ (hs.toFinset : Set (Set X)) := by
    rw [hs.coe_toFinset, ← he]
    exact hz
  obtain ⟨W, hw, hle⟩ := isIrreducible_iff_sUnion_isClosed.mp Z.isIrreducible hs.toFinset
    (fun W hW => hcl W (hs.mem_toFinset.mp hW)) hu
  have hW := hs.mem_toFinset.mp hw
  let Y : Subvariety X := ⟨W, hir W hW, hcl W hW⟩
  have hY : Y ∈ inside A := he.symm ▸ subset_sUnion_of_mem hW
  have heq : Z = Y := by
    by_contra hn
    exact hm Y hY (lt_of_le_of_ne hle hn)
  rw [heq]
  exact hW

namespace Coordinates

/-- A finite list of rational polynomial equations specifies the group in GL. -/
theorem countable_rationalGroups (r : ℕ) : {G : Set (Mat r) | RationalGroup G}.Countable := by
  let P := MvPolynomial (Fin r × Fin r) ℚ
  haveI : Countable P := AddMonoidAlgebra.coeff_injective.countable
  let F (p : Finset P) : Set (Mat r) := {g | g.det ≠ 0 ∧ ∀ f ∈ p,
    MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => g ij.1 ij.2) f = 0}
  apply (countable_range F).mono
  intro G hG
  obtain ⟨p, hp⟩ := RationalGroup.finite_equations hG
  exact ⟨p, Set.ext fun T => (hp T).symm⟩

namespace Variation

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r)

/-- Containment up to integral isometry is transitive. -/
theorem transported_subset_of_mem {G : Set (Mat r)} {i j x : X} (hj : x ∈ V.patch j)
    (hx : x ∈ V.transported i G) :
    V.transported j (V.markedGroup j x) ⊆ V.transported i G := by
  obtain ⟨e, he, hQ, hG⟩ := (V.mem_transported_iff hj).mp hx
  rintro y ⟨l, hl, d, hd, hP, hH⟩
  refine ⟨l, hl, e.comp d, RationalChange.integral_comp he hd, ?_, ?_⟩
  · intro v u
    change pairing (V.Q i) ((e.l * d.l).mulVec v) ((e.l * d.l).mulVec u) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ, hP]
  · intro T ht
    rw [e.comp_act]
    exact hG (hH ht)

/-- The reference marking enters the test only through its rational
pairing and the specified group. -/
theorem countable_transported :
    {A : Set X | ∃ i x, x ∈ V.patch i ∧ A = V.transported i (V.markedGroup i x)}.Countable := by
  let P := Matrix (Fin r) (Fin r) ℚ
  haveI : Countable P := inferInstanceAs (Countable (Fin r → Fin r → ℚ))
  let F (p : P × Set (Mat r)) : Set X :=
    {y | ∃ j, y ∈ V.patch j ∧ ∃ e : RationalChange r, e.integral ∧
      (∀ v u, pairing p.1 (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q j) v u) ∧
      MapsTo e.act (V.markedGroup j y) p.2}
  have h : ((univ : Set P) ×ˢ {G : Set (Mat r) | RationalGroup G}).Countable :=
    countable_univ.prod (countable_rationalGroups r)
  apply (h.image F).mono
  rintro _ ⟨i, x, hx, rfl⟩
  exact ⟨(V.Q i, V.markedGroup i x), ⟨mem_univ _, V.markedGroup_rational hx⟩, rfl⟩

variable [IrreducibleSpace X]

/-- Maximality suffices even for a reference group not attained on
the subvariety. -/
theorem maximal_transported_special (hc : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    (i : X) (G : Set (Mat r)) :
    maximalMembers (inside (V.transported i G)) ⊆ V.data.special := by
  rintro Z ⟨hz, hmax⟩ Y hlt he
  obtain ⟨x, hx, hm⟩ := (V.group_isGreatest Z).1
  have hY := V.subset_transported_of_max (hc Y) (hlt.le hx) (V.covers x) (hm.trans he.symm)
  exact hmax Y (hY.trans (V.transported_subset_of_mem (V.covers x) (hz hx))) hlt

/-- The equivalence uses no closedness assumption on the locus. -/
theorem special_iff_maximal_transported
    (hc : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    {Z : Subvariety X} {i x : X} (hx : x ∈ (Z : Set X)) (hi : x ∈ V.patch i)
    (hm : V.dimPointLie x = V.data.g Z) :
    Z ∈ V.data.special ↔ Z ∈ maximalMembers (inside (V.transported i (V.markedGroup i x))) := by
  constructor
  · intro hz
    refine ⟨V.subset_transported_of_max (hc Z) hx hi hm, fun Y hy hlt => ?_⟩
    obtain ⟨y, hyY, he⟩ := (V.group_isGreatest Y).1
    have h := V.transported_rank (V.markedGroup_rational hi) (hy hyY)
    change V.dimPointLie y ≤ Module.finrank ℂ (V.chartLieSpace hi) at h
    rw [← V.chart_finrank] at h
    exact hz Y hlt (le_antisymm (he.symm.le.trans (h.trans hm.le)) (V.group_mono hlt.le))
  · exact fun hz => V.maximal_transported_special hc i _ hz

theorem special_iff_exists_maximal_transported
    (hc : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X)) {Z : Subvariety X} :
    Z ∈ V.data.special ↔ ∃ i x, x ∈ V.patch i ∧
      Z ∈ maximalMembers (inside (V.transported i (V.markedGroup i x))) := by
  constructor
  · intro hz
    obtain ⟨x, hx, hm⟩ := (V.group_isGreatest Z).1
    exact ⟨x, x, V.covers x, (V.special_iff_maximal_transported hc hx (V.covers x) hm).mp hz⟩
  · rintro ⟨i, x, _, hz⟩
    exact V.maximal_transported_special hc i _ hz

/-- Analytic covers and algebraicity of the reference loci imply
countability of special subvarieties. -/
theorem countable_special (hc : ∀ Y : Subvariety X, AnalyticCover M (Y : Set X))
    (hV : V.ClosedTransported) : V.data.special.Countable := by
  letI := M.noetherian
  let S := {A : Set X | ∃ i x, x ∈ V.patch i ∧ A = V.transported i (V.markedGroup i x)}
  have h : (⋃ A ∈ S, maximalMembers (inside A)).Countable := by
    apply V.countable_transported.biUnion
    rintro _ ⟨i, x, hx, rfl⟩
    exact (finite_maximalMembers_inside (hV i x hx)).countable
  apply h.mono
  intro Z hz
  obtain ⟨i, x, hx, hm⟩ := (V.special_iff_exists_maximal_transported hc).mp hz
  exact mem_iUnion₂.mpr ⟨V.transported i (V.markedGroup i x), ⟨i, x, hx, rfl⟩, hm⟩

end Variation
end Coordinates
end ZilberPink
