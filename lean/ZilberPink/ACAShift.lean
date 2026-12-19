import ZilberPink.ACAWitness
import ZilberPink.ACAIsometry
import ZilberPink.ABSFlow

/-!
# Integral shifts fix persistent tensors

A shift in the auxiliary variable by an integral isometry gives
a finite orbit for each persistent tensor, since the entire orbit
passes the filtration test at one polarized interior point. For
a nilpotent logarithm the tensor is then fixed at all complex times.
-/

namespace ZilberPink.Coordinates.Variation.LogFrameAt

open Tensor Filter Set NormedSpace
open scoped Topology Matrix.Norms.Frobenius

variable {X : Type} [TopologicalSpace X] {n r m k : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {l : Filter X} (D : V.LogFrameAt l) {i : X} {v u : Word r m k → ℂ}
    {g : RationalChange r} {δ : ℂ}

theorem finite_shift_orbit [l.NeBot] (hv : IntegralVec v) (hu : u ∈ copies (V.Q i) D.Q v)
    (hp : ∀ᶠ t in 𝓝 0, ∀ z s, Tensor.weight V.weight V.label s < 0 →
      (rho m k (D.F t z).adjugate).mulVec u s = 0)
    (hi : g.integral) (hQ : ∀ a b, pairing D.Q (g.l.mulVec a) (g.l.mulVec b) = pairing D.Q a b)
    (hs : ∀ᶠ t in 𝓝 0, ∀ z, D.F t (z + δ) = g.l * D.F t z) :
    (range (fun j : ℕ => (rho m k (g.l ^ j)).mulVec u)).Finite := by
  obtain ⟨x,⟨hd,e,he⟩,hp,hs⟩ := (D.transport.and (D.growth.zero.eventually (hp.and hs))).exists
  let F := D.F (D.t x)
  let H := e.l * V.H x x
  have hH : Polarized V.weight V.label D.Q H := (V.polarized x x (V.covers x)).transport_isometry e he.2.1
  have hf (p) : step V.label (F (D.L x)) p = step V.label H p :=
    (he.2.2 p).symm.trans (columnSpace_mul ..).symm
  have heq (j : ℕ) : ∃ z, g.l ^ j * F z = F (D.L x) := by
    induction j with
    | zero => exact ⟨D.L x,by simp⟩
    | succ j ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨z - δ,?_⟩
      have hh : F z = g.l * F (z-δ) := by simpa only [sub_add_cancel] using hs (z-δ)
      rw [pow_succ,mul_assoc,← hh,hz]
  let w := fun j : ℕ => (rho m k (g.l ^ j)).mulVec u
  have hw (j : ℕ) : w j ∈ copies (V.Q i) D.Q v := by
    induction j with
    | zero => simpa only [w,pow_zero,rho_one,Matrix.one_mulVec] using hu
    | succ j ih =>
      refine copy_trans ih (copy_symm ⟨g,hi,hQ,?_⟩)
      simp only [w,Matrix.mulVec_mulVec,← rho_mul,pow_succ',← mul_assoc,g.vl,one_mul]
  obtain ⟨U,hU⟩ := finite_balanced_near_frame hH.mem_polarizedFrames m k (pair m k (V.Q i) v v).re
  refine U.finite_toSet.subset ?_
  rintro _ ⟨j,rfl⟩
  obtain ⟨z,hz⟩ := heq j
  have hdet : (g.l ^ j).det ≠ 0 ∧ (F z).det ≠ 0 := by
    change (F (D.L x)).det ≠ 0 at hd
    rw [← hz,Matrix.det_mul,mul_ne_zero_iff] at hd
    exact hd
  have hint := integral_of_copy hv (hw j)
  have hb : Balanced V.weight V.label H (w j) :=
    (balanced_iff_adjugate_of_twist hH hdet.2 hdet.1 (fun p => by rw [hz,hf]) hint.real
      one_ne_zero (one_smul ℂ _).symm).mpr (hp z)
  exact hU.self_of_nhds H hH (fun _ => rfl) (w j) hint hb (congrArg Complex.re (pair_of_copy (hw j))).le

theorem exists_fixed_witness (hv : IntegralVec v) (hb : D.BoundedWitness i v)
    (hi : g.integral) (hQ : ∀ a b, pairing D.Q (g.l.mulVec a) (g.l.mulVec b) = pairing D.Q a b)
    (hs : ∀ᶠ t in 𝓝 0, ∀ z, D.F t (z + δ) = g.l * D.F t z)
    {N : Mat r} (hn : IsNilpotent N) (he : exp N = g.l) :
    ∃ u ∈ copies (V.Q i) D.Q v, (∀ᶠ x in l, D.Passes x u) ∧
      ∀ z : ℂ, (rho m k (exp (z • N))).mulVec u = u := by
  obtain ⟨u,hu,hp⟩ := D.exists_persistent_witness hv hb
  obtain ⟨_,hb⟩ := hb
  letI : l.NeBot := by
    constructor
    intro h
    subst l
    exact hb eventually_bot
  refine ⟨u,hu,(D.growth.zero.eventually hp).mono fun x hx => hx (D.L x),?_⟩
  have hh := D.finite_shift_orbit hv hu hp hi hQ hs
  rw [← he] at hh
  exact fixed_exp_of_finite_powers hn hh

end ZilberPink.Coordinates.Variation.LogFrameAt
