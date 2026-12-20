import ZilberPink.GradingProjectorAction
import ZilberPink.GradingProjectorTensor
import ZilberPink.SmoothMarkedDescent
import ZilberPink.PointWitnessInput

/-!
# A projector of insufficient orbit rank cannot persist on a germ of the input
-/

namespace ZilberPink.Coordinates.GradingProjector

open Function Set Filter
open scoped Topology
noncomputable section

open Module Matrix
variable {r : ℕ} {B : ModelObj} {V : Variation B.M r} {Y : Subvariety B.X} {x : B.X}

open EndHodge
variable {R : Submodule ℂ (Mat r)} {c : ℂ}

theorem no_persistence (hx : x ∈ (Y : Set B.X)) (hr : RationalSpace R) (hc : GradingLie.Closed R)
    (ha : GradingLie.fiber V x ∈ R) (ht : Filtered.rank (parabolicSpace V.label (V.H x x)) R < V.data.a Y)
    (P : Projector (form (V.Q x)) (subspace R)) (hn : c ≠ 0) :
    ¬ B.M.Near x (fun y => y ∈ (Y : Set B.X) →
      Tensor.Balanced 0 (label (label V.label)) (action (action (V.H x y))) (vector c P.val)) := by
  intro h
  obtain ⟨y,hy,hi,hk,_,_,_,he⟩ := V.exists_max_group_near_smooth B.smooth hx (V.covers x) h
  have hb := V.polarized x y hi
  have hm := (balanced_vector (EndHodge.polarized hb) hn P.val).mp (hk hy)
  have hh := P.normalized (w:=V.weight) hr hb.basis hm
  have hd : V.chartLieSpace hi ≤ lieSpace (rational_normalizer hr) :=
    lieSpace_mono _ _ hh
  have hu := GradeProjection.rank_le_of_normalizes (V.polarized x x (V.covers x)).basis ha hc
    (fun X (hX : X ∈ V.chartLieSpace hi) => lie_normalizer_iff.mp (hd hX))
  exact ht.not_ge (he ▸ hu)

theorem has_vector {N : ℕ} {s : ℤ} (hx : x ∈ (Y : Set B.X)) (h : Cert V x N s) (hs : s < V.data.a Y) :
    PointWitness.HasExtraIn V.endomorphisms.endomorphisms Y {(1,1)} ((N:ℝ)^2*r^2) x := by
  obtain ⟨R,P,hr,hc,ha,ht,d,hd,hN,hi⟩ := h
  let u := vector (d:ℂ) P.val
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  have hB := V.polarized x x (V.covers x)
  have he := no_persistence hx hr hc ha (ht.trans_lt hs) P hn
  have hz : u ≠ 0 := by
    intro hh
    change vector (d:ℂ) P.val = 0 at hh
    rw [hh] at he
    exact he ((V.openPatch x x (V.covers x)).mono fun _ _ _ _ _ => by simp)
  have hm := (balanced_vector (EndHodge.polarized hB) hn P.val).mpr (P.commute hB hr hc ha)
  refine ⟨1,1,0,u,by simp,⟨integral_vector hi,hm,fun _ _ => zero_mul _⟩,hz,he,?_⟩
  change (Tensor.pair 1 1 (form (form (V.Q x))) u u).re ≤ _
  rw [show u = Tensor.singleWord (pack ((d:ℂ) • P.val)) from rfl,Tensor.pair_singleWord,
    P.pairing (EndHodge.polarized hB)]
  have hd' : (d:ℂ)^2 = (d.natAbs:ℂ)^2 := by
    have hf : d^2 = (d.natAbs:ℤ)^2 := by rw [Int.natCast_natAbs,sq_abs]
    simpa only [Int.cast_pow,Int.cast_natCast] using congrArg (fun v : ℤ => (v:ℂ)) hf
  have hk : finrank ℂ (subspace R) ≤ r*r := by simpa [Vec] using (subspace R).finrank_le
  rw [hd',←Nat.cast_pow,←Nat.cast_mul,Complex.natCast_re]
  exact_mod_cast (show d.natAbs^2 * finrank ℂ (subspace R) ≤ N^2*r^2 from
    Nat.mul_le_mul (Nat.pow_le_pow_left hN _) (by simpa only [pow_two] using hk))

end
end ZilberPink.Coordinates.GradingProjector
