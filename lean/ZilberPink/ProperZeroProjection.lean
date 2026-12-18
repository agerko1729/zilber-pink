import Mathlib.Topology.Maps.Proper.Basic
import ZilberPink.FiberImage
import ZilberPink.AnalyticDomainClosure

/-!
# Projecting local holomorphic equations with bounded auxiliary coordinates

When the auxiliary affine coordinates stay in a compact set
near the reference parameter, one can eliminate them one at
a time. Properness of the projection implies this bound.
This gives a sufficient test for equations on a domain quotient.
-/

namespace ZilberPink.Coordinates

open ComplexGerms Filter Set Module
open scoped Topology

variable {d m : ℕ}

private theorem scalar_projection {S : Set (Vec d × ℂ)} {x : Vec d}
    (hb : Weierstrass.BoundedNear S x) (hc : ∀ w, ZerosAt S (x, w)) :
    ZerosAt {y | ∃ w, (y, w) ∈ S} x := by
  refine Weierstrass.image_zeros hb (fun w => Weierstrass.vertical_of_equations (hc w) ?_) hc
  by_contra! hh
  let g := fun z : ℂ => (x, w + z)
  let T := g ⁻¹' S
  have h (z) : ZerosAt T z :=
    (hc (w + z)).preimage (analyticAt_const.prod (analyticAt_const.add analyticAt_id)) rfl
  have hcl : IsClosed (interior T) :=
    isClosed_of_closure_subset fun z hz => (h z).mem_interior_of_closure_interior hz
  have hn : (interior T).Nonempty := ⟨0, mem_interior_iff_mem_nhds.mpr hh⟩
  have hu := (isClopen_iff.mp ⟨hcl, isOpen_interior⟩).resolve_left hn.ne_empty
  obtain ⟨K, hk, he⟩ := hb
  have hall : K = univ := by
    apply eq_univ_of_forall
    intro z
    have ht : z - w ∈ T := interior_subset (hu.symm ▸ mem_univ _)
    change (x, w + (z - w)) ∈ S at ht
    rw [add_sub_cancel] at ht
    exact he.self_of_nhds z ht
  exact noncompact_univ ℂ (hall ▸ hk)

private theorem scalar_projection_prod {S : Set ((Vec d × Vec m) × ℂ)} {x : Vec d × Vec m}
    (hb : ∃ K : Set ℂ, IsCompact K ∧ ∀ᶠ y in 𝓝 x, ∀ z, (y, z) ∈ S → z ∈ K)
    (hc : ∀ w, ZerosAt S (x, w)) : ZerosAt {y | ∃ z, (y, z) ∈ S} x := by
  let n := finrank ℂ (Vec d × Vec m)
  let e : (Vec d × Vec m) ≃L[ℂ] Vec n := (finBasis ℂ (Vec d × Vec m)).equivFun.toContinuousLinearEquiv
  let G := fun v : Vec n × ℂ => (e.symm v.1, v.2)
  let R := G ⁻¹' S
  obtain ⟨K, hk, he⟩ := hb
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.symm_apply_apply] using e.symm.continuous.tendsto (e x)
  have hK : Weierstrass.BoundedNear R (e x) := ⟨K, hk, ht.eventually he⟩
  have hz (w : ℂ) : ZerosAt R (e x, w) :=
    (hc w).preimage (((e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst).prod analyticAt_snd)
      (by simp [G])
  have h := (scalar_projection hK hz).preimage (e.toContinuousLinearMap.analyticAt x) rfl
  exact h.congr (.of_forall fun _ => by simp [R, G])

theorem zerosAt_projection_of_bounded {S : Set (Vec d × Vec m)} {x : Vec d}
    (hb : ∃ K : Set (Vec m), IsCompact K ∧ ∀ᶠ y in 𝓝 x, ∀ z, (y, z) ∈ S → z ∈ K)
    (hc : ∀ w, ZerosAt S (x, w)) : ZerosAt {y | ∃ z, (y, z) ∈ S} x := by
  induction m with
  | zero =>
    have h := (hc 0).preimage (g := fun y => (y, 0)) (analyticAt_id.prod analyticAt_const) rfl
    refine h.congr (.of_forall fun y => ⟨fun hy => ⟨0, hy⟩, ?_⟩)
    rintro ⟨w, hw⟩
    rwa [Subsingleton.elim w 0] at hw
  | succ m ih =>
    let G := fun v : (Vec d × Vec m) × ℂ => (v.1.1, (Fin.cons v.2 v.1.2 : Vec (m + 1)))
    let R := G ⁻¹' S
    let T := {u | ∃ w, (u, w) ∈ R}
    obtain ⟨K, hk, he⟩ := hb
    have hG (v) : AnalyticAt ℂ G v := by
      refine (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_pi_iff.mpr fun i => ?_)
      exact Fin.cases analyticAt_snd (analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_fst)) i
    have ht (z : Vec m) : ZerosAt T (x, z) := by
      refine scalar_projection_prod ?_ fun w =>
        (hc (Fin.cons w z)).preimage (hG ((x, z), w)) rfl
      refine ⟨_, hk.image (continuous_apply 0), ?_⟩
      filter_upwards [(continuous_fst.tendsto (x, z)).eventually he] with u hu w hw
      exact ⟨Fin.cons w u.2, hu _ hw, rfl⟩
    have htail : Continuous (fun u : Vec (m + 1) => Fin.tail u) :=
      continuous_pi fun j => continuous_apply j.succ
    have hK : ∃ L : Set (Vec m), IsCompact L ∧ ∀ᶠ y in 𝓝 x, ∀ z, (y, z) ∈ T → z ∈ L := by
      refine ⟨_, hk.image htail, ?_⟩
      filter_upwards [he] with y hy z hz
      obtain ⟨w, hw⟩ := hz
      exact ⟨Fin.cons w z, hy _ hw, Fin.tail_cons _ _⟩
    refine (ih hK ht).congr (.of_forall fun y => ?_)
    constructor
    · rintro ⟨z, w, hw⟩
      exact ⟨Fin.cons w z, hw⟩
    · rintro ⟨z, hz⟩
      refine ⟨Fin.tail z, z 0, ?_⟩
      change (y, Fin.cons (z 0) (Fin.tail z)) ∈ S
      rwa [Fin.cons_self_tail]

theorem zerosAt_projection_of_proper {S : Set (Vec d × Vec m)} {x : Vec d}
    (hp : IsProperMap (fun u : S => u.val.1)) (hc : ∀ w, ZerosAt S (x, w)) :
    ZerosAt {y | ∃ z, (y, z) ∈ S} x := by
  refine zerosAt_projection_of_bounded ?_ hc
  have h := hp.isCompact_preimage (isCompact_closedBall x 1)
  have hf : Continuous (fun u : S => u.val.2) := continuous_snd.comp continuous_subtype_val
  refine ⟨_, h.image hf, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy z hz
  exact ⟨⟨(y, z), hz⟩, hy, rfl⟩

namespace DomainQuotient

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)} {A : Set (DomainQuotient Γ D)}

/-- The local relation has auxiliary affine coordinates. The
projection to the flag parameters is proper. -/
theorem AnalyticSubset.of_proper_projections (hc : IsClosed A)
    (hp : ∀ (C : D), project C ∈ A → ∀ (k : ℕ) (L : Parameter C k),
      ∃ (m : ℕ) (S : Set (Vec k × Vec m)), IsProperMap (fun u : S => u.val.1) ∧
        (∀ w, ZerosAt S (0, w)) ∧ ∀ᶠ t in 𝓝 0, L.toQuotient Γ t ∈ A ↔ ∃ w, (t, w) ∈ S) :
    AnalyticSubset A := by
  refine ⟨hc, fun C hC k L => ?_⟩
  obtain ⟨m, S, hs, ha, he⟩ := hp C hC k L
  exact (zerosAt_projection_of_proper hs ha).congr (he.mono fun _ h => h.symm)

end DomainQuotient
end ZilberPink.Coordinates
