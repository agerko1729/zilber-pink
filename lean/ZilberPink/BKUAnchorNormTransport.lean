import ZilberPink.NFFinite
import ZilberPink.WeilTransport
import ZilberPink.DetectorTransport

/-!
# Two squared Weil norms along a finite monodromy orbit

The first norm measures the whole vector. The second measures its
difference from the component of index p. Both are invariant under
changes of marking and, for finite-orbit vectors, along paths.
-/

namespace ZilberPink.Coordinates

open Set Matrix FixedPart
open scoped ComplexOrder
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B C : Mat r} {Q R : Matrix (Fin r) (Fin r) ℚ}

namespace AnchorNorm

def pair (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) (p : ℤ) (v : Vec r) : ℝ × ℝ :=
  (MetricCompact.quadratic (weilForm w a Q B) v,
    MetricCompact.quadratic (weilForm w a Q B) (v - hodgeComponent a B v p))

theorem zero_iff (hB : Polarized w a Q B) (p : ℤ) (v : Vec r) :
    (pair w a Q B p v).2 = 0 ↔ v ∈ piece a B p := by
  rw [piece_iff_component hB.basis]
  constructor
  · intro h
    by_contra hn
    have he : v - hodgeComponent a B v p ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
    exact (Complex.lt_def.mp ((weil_posDef hB).dotProduct_mulVec_pos he)).1.ne' h
  intro h
  simp [pair,h,MetricCompact.quadratic]

private theorem quadratic_eq (e : RationalChange r)
    (he : ∀ v u, pairing R (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (v : Vec r) (ht : e.l.mulVec ((torusOperator w a B Complex.I).mulVec v) =
      (torusOperator w a C Complex.I).mulVec (e.l.mulVec v)) :
    MetricCompact.quadratic (weilForm w a R C) (e.l.mulVec v) = MetricCompact.quadratic (weilForm w a Q B) v := by
  unfold MetricCompact.quadratic weilForm
  simp only [← mulVec_mulVec,dotProduct_transpose_mulVec,← pairing_eq_dotProduct]
  rw [←ht,e.star_mulVec_l,he]

theorem pair_eq (hB : Polarized w a Q B) (hC : Polarized w a R C) (e : RationalChange r)
    (he : ∀ v u, pairing R (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) (p : ℤ) (v : Vec r)
    (hc : e.l.mulVec (hodgeComponent a B v p) = hodgeComponent a C (e.l.mulVec v) p)
    (ht : e.l.mulVec ((torusOperator w a B Complex.I).mulVec v) =
      (torusOperator w a C Complex.I).mulVec (e.l.mulVec v)) :
    pair w a R C p (e.l.mulVec v) = pair w a Q B p v := by
  refine Prod.ext (quadratic_eq e he v ht) ?_
  simp only [pair,← hc,← mulVec_sub]
  apply quadratic_eq e he
  simp only [mulVec_sub,ht,hc,weil_piece hB (hodgeComponent_mem a B v p),
    weil_piece hC (hodgeComponent_mem a C (e.l.mulVec v) p),mulVec_smul]

theorem component_eq_of_image (hB : B.det ≠ 0) (hC : C.det ≠ 0) (e : RationalChange r)
    (he : ∀ q, e.l.mulVec '' piece a B q = piece a C q) (p : ℤ) (v : Vec r) :
    e.l.mulVec (hodgeComponent a B v p) = hodgeComponent a C (e.l.mulVec v) p := by
  have hm (q : ℤ) : piece a (e.l*B) q = piece a C q := (columnSpace_mul ..).trans (he q)
  have hd : (e.l*B).det ≠ 0 := by rw [det_mul];exact mul_ne_zero e.det_left_ne_zero hB
  calc
    _ = hodgeComponent a (e.l*B) (e.l.mulVec v) p := by
      rw [component_transport,mulVec_mulVec,e.vl,one_mulVec]
    _ = _ := by rw [component_eq,component_eq,proj_eq hd hC hm,proj_eq hd hC hm]

end AnchorNorm

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {i j x z : X}

def anchorNorm (i x : X) (p : ℤ) (v : Vec r) := AnchorNorm.pair V.weight V.label (V.Q i) (V.H i x) p v

theorem anchorNorm_transition (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) (p : ℤ) (v : Vec r) :
    V.anchorNorm i x p ((V.transition hi hj).l.mulVec v) = V.anchorNorm j x p v := by
  let e := V.transition hi hj
  have hB := V.polarized j x hj
  have hC := V.polarized i x hi
  have he : ∀ q, e.l.mulVec '' piece V.label (V.H j x) q = piece V.label (V.H i x) q :=
    V.compatibility i j x hi hj
  have hh : e.l.map (starRingEnd ℂ) = e.l := by
    ext k l
    obtain ⟨q,hq⟩ := e.l_rat k l
    simp [←hq]
  refine AnchorNorm.pair_eq hB hC e (V.isometry i j x hi hj) p v
    (AnchorNorm.component_eq_of_image hB.basis hC.basis e he p v) ?_
  rw [mulVec_mulVec,mulVec_mulVec,intertwine_torusOperator hB hC hh (e.step_image hB.basis hC.basis he)]

theorem anchorNorm_transport [IrreducibleSpace X] (hs : M.Smooth) {v : Vec r} (hv : V.FiniteMonodromyOrbit z v)
    (γ : Path (M.point z) (M.point x)) (p : ℤ) :
    V.anchorNorm x x p ((V.transportChange γ).l.mulVec v) = V.anchorNorm z z p v :=
  AnchorNorm.pair_eq (V.polarized z z (V.covers z)) (V.polarized x x (V.covers x))
    (V.transportChange γ) (V.transportChange_isometry γ) p v
    (V.transport_hodgeComponent_smooth hs hv γ p) (V.transport_torusOperator_smooth hs hv γ Complex.I)

end Variation
end
end ZilberPink.Coordinates
