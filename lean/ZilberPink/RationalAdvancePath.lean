import ZilberPink.RationalAdvanceMark
import ZilberPink.ComparisonTransportSector
import ZilberPink.GradingProjectorMarkCert

/-! The full point Lie space has a well-defined least projector denominator
at maximal group dimension. Integral paths carry every clearing integer. -/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set Function Filter GradingProjector
open scoped Topology
noncomputable section

open EndHodge

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

def ClearsAtMax (Y : Subvariety B.X) (n : ℕ) : Prop :=
  ∃ z ∈ (Y : Set B.X), V.dimPointLie z = V.data.g Y ∧
    ∃ (P : Projector (form (V.Q z)) (subspace (V.pointLieSpace z))) (d : ℤ),
      d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs = n

theorem exists_clearsAtMax (Y : Subvariety B.X) : ∃ n, ClearsAtMax V Y n := by
  obtain ⟨z,hz,hm⟩ := (V.group_isGreatest Y).1
  have hB := V.polarized z z (V.covers z)
  let hG := V.markedGroup_rational (V.covers z)
  obtain ⟨P,_⟩ := exists_projector_lie hB (GradingLie.rational_lie hG) (GradingLie.closed_lie hG)
    (grade_mem_lie _ _ _ hB.basis)
  obtain ⟨d,hd,hi⟩ := P.clears
  exact ⟨_,z,hz,hm,P,d,hd,hi,rfl⟩

open Classical in
def lieDenominator (Y : Subvariety B.X) : ℕ := Nat.find (exists_clearsAtMax V Y)

theorem lieDenominator_spec (Y : Subvariety B.X) : ClearsAtMax V Y (lieDenominator V Y) := by
  classical exact Nat.find_spec (exists_clearsAtMax V Y)

theorem lieDenominator_le {Y : Subvariety B.X} {n : ℕ} (h : ClearsAtMax V Y n) :
    lieDenominator V Y ≤ n := by
  classical exact Nat.find_min' (exists_clearsAtMax V Y) h

theorem exact_certificate {Y : Subvariety B.X} {x : B.X} (hx : x ∈ (Y : Set B.X)) :
    ∃ (R : Submodule ℂ (Mat r)) (P : Projector (form (V.Q x)) (subspace R)),
      RationalSpace R ∧ GradingLie.Closed R ∧ GradingLie.fiber V x ∈ R ∧
      Filtered.rank (parabolicSpace V.label (V.H x x)) R = V.data.a Y ∧
      ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs = lieDenominator V Y := by
  obtain ⟨z,hz,hm,P,d,hd,hi,hn⟩ := lieDenominator_spec V Y
  obtain ⟨e,R,he,hQ,heq,hr,hc,hg,hk⟩ := exists_marked_lie V B.smooth hz hm hx
  obtain ⟨P',_,hP⟩ := P.exists_marked he (V.polarized z z (V.covers z)).nondegenerate
    (V.polarized x x (V.covers x)).nondegenerate hQ heq
  exact ⟨R,P',hr,hc,hg,hk,d,hd,hP d hi,hn⟩

theorem cert {Y : Subvariety B.X} {x : B.X} (hx : x ∈ (Y : Set B.X)) :
    Cert V x (lieDenominator V Y) (V.data.a Y) := by
  obtain ⟨R,P,hr,hc,hg,hk,d,hd,hi,hn⟩ := exact_certificate V hx
  exact ⟨R,P,hr,hc,hg,hk.le,d,hd,hn.le,hi⟩

theorem transport_projector {z x : B.X} (γ : Path (B.M.point z) (B.M.point x))
    (P : Projector (form (V.Q z)) (subspace (V.pointLieSpace z))) :
    ∃ P' : Projector (form (V.Q x)) (subspace (lieSpace
      (rational_pointGroup V.weight V.label _ (V.polarized_transportedFrame γ).basis))),
      ∀ d : ℤ, FixedSpan.Integral ((d:ℂ) • P.val) ↔ FixedSpan.Integral ((d:ℂ) • P'.val) := by
  let e := V.transportChange γ
  let G := pointGroup V.weight V.label (V.transportedFrame γ).val
  let hG : RationalGroup G := rational_pointGroup _ _ _ (V.polarized_transportedFrame γ).basis
  have he : e.act '' V.markedGroup z z = G := (V.pointGroup_transportedFrame γ).symm
  have heq : e.act '' (V.pointLieSpace z : Set (Mat r)) = (lieSpace hG : Set (Mat r)) := by
    have h : MapsTo e.reverse.act G (V.markedGroup z z) := by
      rw [←he]
      rintro _ ⟨T,hT,rfl⟩
      rwa [e.reverse_act]
    refine subset_antisymm (image_subset_iff.mpr (e.maps_lie (image_subset_iff.mp he.le))) ?_
    exact fun T hT => ⟨_,e.reverse.maps_lie h hT,e.act_reverse T⟩
  obtain ⟨P',hp,hi⟩ := P.exists_marked (V.transportChange_integral γ)
    (V.polarized z z (V.covers z)).nondegenerate (V.polarized x x (V.covers x)).nondegenerate
    (V.transportChange_isometry γ) heq
  refine ⟨P',fun d => ⟨hi d,fun h => ?_⟩⟩
  have he' : e.endChange.integral := RationalChange.endChange_integral (V.transportChange_integral γ)
  have hg := integral_conjugate (show e.endChange.reverse.integral from ⟨he'.2,he'.1⟩) h
  change P'.val = e.endChange.act P.val at hp
  rwa [hp,e.endChange.reverse_act] at hg

theorem scale_bound (C k d x y : ℕ) :
    C*(1+(2+x)^d*y)^k ≤ (2+x+y)^(C+(d+1)*k) := by
  have hb : (2+x)^d ≤ (2+x+y)^d := Nat.pow_le_pow_left (by omega) _
  have h₁ : 1 ≤ (2+x+y)^d := one_le_pow₀ (by omega)
  have hc : C ≤ (2+x+y)^C := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  rw [pow_add,pow_mul,pow_succ]
  refine Nat.mul_le_mul hc (Nat.pow_le_pow_left ?_ _)
  calc
    _ ≤ (2+x+y)^d+(2+x+y)^d*y := Nat.add_le_add h₁ (Nat.mul_le_mul_right y hb)
    _ = (2+x+y)^d*(1+y) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem denominator_bound (hM : B.M.StableOverAlgebraics) :
    ∃ N : ℕ, ∀ Y : Subvariety B.X, Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) →
      lieDenominator V Y ≤ (2+B.M.chartCost Y+V.intrinsicHeight Y)^N := by
  let x : B.X := Classical.choice inferInstance
  obtain ⟨a,ha⟩ := V.exists_path_of_intrinsic_height B.smooth hM x
  obtain ⟨C,k,hk⟩ := denominator_of_hodge_height V.weight V.label (V.Q x)
  refine ⟨C+(a+1)*k,fun Y hY => ?_⟩
  obtain ⟨z,hz,hm,P,_⟩ := lieDenominator_spec V Y
  obtain ⟨γ,hγ⟩ := ha Y hY z hz hm
  obtain ⟨P',hp⟩ := transport_projector V γ P
  obtain ⟨d,hd,hi,hs⟩ := hk _ (V.polarized_transportedFrame γ) P'
  refine (lieDenominator_le V ⟨z,hz,hm,P,d,hd,(hp d).mpr hi,rfl⟩).trans (hs.trans ?_)
  exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_left hγ 1) k)).trans
    (scale_bound C k a _ _)


end
end ZilberPink.Coordinates.RationalAdvance
