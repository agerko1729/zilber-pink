import ZilberPink.TotalFamilyAtlas

/-! The integral local system on the analytic total space, its
Hodge splitting, and pullback to any projective model. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
  {H : BoundaryFamily.Data E r} {s : E} {F U W : E × ℂ → Mat r} {z : ℂ} {Γ : Subgroup (RationalChange r)}

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {O : Set E}
namespace Atlas
variable (D : Atlas H F w a Q Γ O) {i j k : space H O} {p : E × ℂ}

def latticeCore : FiberBundleCore (space H O) (space H O) (Fin r → ℤ) where
  baseSet i := Subtype.val ⁻¹' D.patch i
  isOpen_baseSet i := (D.isOpen_patch i).preimage continuous_subtype_val
  indexAt := id
  mem_baseSet_at u := D.covers u
  coordChange i j u := (D.change j i u.val).mulVec
  coordChange_self i u hu v := by rw [D.self hu,one_mulVec]
  continuousOn_coordChange i j p hp := by
    have hm : ∀ᶠ z : space H O in 𝓝 p.1, D.change j i z.val = D.change j i p.1.val :=
      continuous_subtype_val.continuousAt.eventually (D.locallyConstant hp.1.2 hp.1.1)
    have hv : ∀ᶠ v in 𝓝 p.2, v = p.2 := by simp [nhds_discrete]
    apply ContinuousAt.continuousWithinAt
    apply Filter.EventuallyEq.continuousAt (y := (D.change j i p.1.val).mulVec p.2)
    filter_upwards [continuousAt_fst.eventually hm,continuousAt_snd.eventually hv] with q hq hq'
    rw [hq,hq']
  coordChange_comp i j k u hu v := by rw [mulVec_mulVec,D.cocycle hu.2 hu.1.2 hu.1.1]

theorem lattice_isCoveringMap : IsCoveringMap D.latticeCore.proj := FiberBundle.isCoveringMap

def hodge (i : space H O) (p : E × ℂ) : Mat r := by
  classical
  exact if h : p ∈ D.patch i then (D.polarized h).2.choose else 0

theorem hodge_spec (hi : p ∈ D.patch i) : Polarized w a Q (D.hodge i p) ∧
    ∀ t, step a (D.flags i p) t = step a (D.hodge i p) t := by
  rw [hodge,dif_pos hi]
  exact (D.polarized hi).2.choose_spec

theorem isometric (hi : p ∈ D.patch i) (hj : p ∈ D.patch j) (v u : Vec r) :
    let M := (D.change i j p).map (Int.castRingHom ℂ)
    pairing Q (M.mulVec v) (M.mulVec u) = pairing Q v u := by
  obtain ⟨e,he,he'⟩ := D.locally hi hj
  rw [D.cast_change hi hj,he'.self_of_nhds]
  exact D.isometry he v u

theorem compatible (hi : p ∈ D.patch i) (hj : p ∈ D.patch j) (q : ℤ) :
    ((D.change i j p).map (Int.castRingHom ℂ)).mulVec '' piece a (D.hodge j p) q = piece a (D.hodge i p) q := by
  obtain ⟨e,_,he⟩ := D.locally hi hj
  rw [D.cast_change hi hj,he.self_of_nhds]
  apply e.piece_image_of_step (D.hodge_spec hj).1 (D.hodge_spec hi).1 _ q
  intro t
  rw [←(D.hodge_spec hi).2,←(D.hodge_spec hj).2,←he.self_of_nhds]
  have hs (M T : Mat r) : step a (M*T) t = M.mulVec '' step a T t := columnSpace_mul ..
  rw [←hs,comparison,flags,flags,flat,flat,mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (D.det hj))]

theorem transverse {d : ℕ} {g : Vec d → E × ℂ} (hg : AnalyticAt ℂ g 0) (hi : g 0 ∈ D.patch i) :
    HorizontalFrame a (D.hodge i ∘ g) (D.flags i ∘ g) := by
  have ha := D.analytic hi
  have hb := ha.comp hg
  have hd := (D.polarized hi).1
  have hh := hg.continuousAt.eventually ((D.isOpen_patch i).eventually_mem hi)
  refine ⟨fun k j => ((LogDegree.entry k j).analyticAt _).comp hb,
    hh.mono (fun t ht => ⟨(D.polarized ht).1,(D.hodge_spec ht).2⟩),?_⟩
  intro v j
  let B := D.flags i ∘ g
  have hu : velocity B v 0 ∈ endFiltration a (B 0) (-1) := by
    rw [show velocity B v 0 = _ from velocity_comp ha.differentiableAt hg.differentiableAt v]
    exact D.horizontal _ hi.1.1 _ _ hi.2 _
  have hv := (velocity_mem_iff (B:=B) (x:=0) hd v (-1)).mp hu
  have he : tangent B v = fderiv ℂ B 0 v :=
    Matrix.ext fun l m => (directional_entry hb.differentiableAt v l m).symm
  apply (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr hd) _ _).mpr
  intro k hk
  change ((B 0)⁻¹ * tangent B v) k j = 0
  rw [he]
  exact hv k j (by omega)

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
  (f : X → space H O) (hc : Continuous (f ∘ M.value))
  (ha : ∀ d (g : Vec d → X), M.Plot g → AnalyticAt ℂ (fun t => (f (g t)).val) 0)

def variation : Variation M r where
  weight := w
  label := a
  patch i := {y | (f y).val ∈ D.patch (f i)}
  covers i := D.covers (f i)
  openPatch i y h := (M.eventually_point_iff y (fun t => (f (M.value t)).val ∈ D.patch (f i))).mp
    ((continuous_subtype_val.comp hc).continuousAt.eventually ((D.isOpen_patch _).eventually_mem h))
  change i j y := D.change (f i) (f j) (f y).val
  id_change _ _ h := D.self h
  cocycle _ _ _ _ hi hj hk := D.cocycle hi hj hk
  locallyConstant i j y hi hj := (M.eventually_point_iff y
    (fun t => D.change (f i) (f j) (f (M.value t)).val = D.change (f i) (f j) (f y).val)).mp
    ((continuous_subtype_val.comp hc).continuousAt.eventually (D.locallyConstant hi hj))
  Q _ := Q
  H i y := D.hodge (f i) (f y).val
  polarized _ _ hi := (D.hodge_spec hi).1
  isometry _ _ _ hi hj := D.isometric hi hj
  compatibility _ _ _ hi hj := D.compatible hi hj
  transversality i d g hg hi := ⟨_,D.transverse (i:=f i) (ha d g hg) hi.self_of_nhds⟩

end Atlas
end
end ZilberPink.Fuchsian.TotalFamily
