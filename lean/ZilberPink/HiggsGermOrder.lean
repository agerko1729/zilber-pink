import ZilberPink.HiggsGermGlobal

/-!
# Increasing the order of a horizontal infinitesimal deformation

A field lifting locally with derivative in step -1
projects, at its lowest negative degree, to a section
annihilated by the Higgs field. Vanishing of graded
sections allows induction up to step zero.
-/

namespace ZilberPink.Coordinates.HiggsGerm

open Matrix Set Filter SplitAnalytic FixedPart AffineLine PlaneVariation
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {p : ℤ} {V : Variation (model P) r} {f : Space P → Vec r}

theorem patch_component {x y : Space P} (hy : y ∈ V.patch x) (v : Vec r) (p : ℤ) :
    hodgeComponent V.label (V.H x y) ((V.patchMatrix x y).mulVec v) p =
      (V.patchMatrix x y).mulVec (hodgeComponent V.label (V.H y y) v p) := by
  let e := V.transition hy (V.covers y)
  have he : ∀ q, piece V.label (V.H x y) q = piece V.label (e.l * V.H y y) q :=
    fun q => (V.compatibility _ _ _ hy (V.covers y) q).symm.trans (columnSpace_mul ..).symm
  have hd : (e.l * V.H y y).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero e.det_left_ne_zero (V.polarized _ _ (V.covers y)).basis
  have hk := proj_eq (V.polarized _ _ hy).basis hd he
  change hodgeComponent _ _ (e.l.mulVec v) p = e.l.mulVec _
  rw [component_eq,hk,hk,← component_eq,component_transport,mulVec_mulVec,e.vl,one_mulVec]

def component (V : Variation (model P) r) (f : Space P → Vec r) (p : ℤ) (x : Space P) :=
  hodgeComponent V.label (V.H x x) (f x) p

def Above (V : Variation (model P) r) (f : Space P → Vec r) (p : ℤ) : Prop :=
  ∀ x, f x ∈ step V.label (V.H x x) p

def Infinitesimal (V : Variation (model P) r) (f : Space P → Vec r) : Prop :=
  ∀ x, ∃ v : ℂ → Vec r, AnalyticAt ℂ v (coord x) ∧ ∀ᶠ t in 𝓝 (coord x),
    v t = (V.patchMatrix x (line P t)).mulVec (f (line P t)) ∧ deriv v t ∈ step V.label (V.H x (line P t)) (-1)

theorem Infinitesimal.field (h : Infinitesimal V f) (hp : p < 0) (ha : Above V f p) :
    Field V p (component V f p) := by
  intro x
  obtain ⟨v,hv,he⟩ := h x
  have hk : ∀ᶠ t in 𝓝 (coord x), line P t ∈ V.patch x :=
    (line_curve P).near (coord_notMem x) (by rw [line_coord]; exact V.openPatch x x (V.covers x))
  refine ⟨v,hv,?_⟩
  filter_upwards [he,hk] with t ht hy
  rw [ht.1]
  refine ⟨?_,step_incl (show p ≤ -1 by omega) ht.2,patch_component hy _ _⟩
  rw [← V.transition_step hy (V.covers (line P t))]
  exact ⟨_,ha _,rfl⟩

theorem Above.succ (h : Above V f p) (he : component V f p = 0) : Above V f (p+1) := by
  intro x
  have hu : hodgeComponent V.label (V.H x x) (f x) p = 0 := congrFun he x
  rw [component_of_step (V.polarized _ _ (V.covers x)).basis (h x),sub_eq_zero] at hu
  rw [hu]
  exact projection_mem ..

theorem Infinitesimal.vertical (h : Infinitesimal V f)
    (hs : ∀ p < 0, Subpower P (size V p (component V f p)))
    (he : ∀ p < 0, ∀ g, Field V p g → Subpower P (size V p g) → g = 0) : Above V f 0 := by
  have hk (n : ℕ) : Above V f (-(n:ℤ)) → Above V f 0 := by
    induction n with
    | zero => exact id
    | succ n ih =>
      intro ha
      have hp : -(↑(n+1):ℤ) < 0 := by omega
      have hh := ha.succ (he _ hp _ (h.field hp ha) (hs _ hp))
      apply ih
      rwa [show -(↑(n+1):ℤ)+1 = -↑n by omega] at hh
  apply hk (Finset.univ.sup (fun i => (V.label i).natAbs))
  intro x
  apply (FiniteMonodromy.mem_columns (V.polarized _ _ (V.covers x)).basis _ _).mpr
  intro i hi
  change ¬ -(↑(Finset.univ.sup (fun j => (V.label j).natAbs)):ℤ) ≤ V.label i at hi
  have ht := Finset.le_sup (f := fun j => (V.label j).natAbs) (Finset.mem_univ i)
  change (V.label i).natAbs ≤ _ at ht
  have : -((V.label i).natAbs:ℤ) ≤ V.label i := by rw [Int.natCast_natAbs]; exact neg_abs_le _
  omega

end
end ZilberPink.Coordinates.HiggsGerm
