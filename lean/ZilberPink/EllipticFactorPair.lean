import ZilberPink.CorrespondencePoint

/-!
# The rational projective classes of elliptic Hodge lines
-/

namespace ZilberPink.Legendre.Factors

open Coordinates UpperCharts HodgeSum Coupled Set
noncomputable section

def Related (x y : ℂ) : Prop := ∃ e : RationalChange 2, Matches e.l x y

variable {x y z : ℂ}

theorem Related.refl (x : ℂ) : Related x x :=
  ⟨1,show Matches (1 : Mat 2) x x by simp [Matches]⟩

theorem Related.symm (h : Related x y) : Related y x := by
  obtain ⟨e,he⟩ := h
  exact ⟨e⁻¹,show Matches e.v y x from Matrix.inv_eq_right_inv e.lv ▸ he.inverse⟩

theorem Related.trans (h : Related x y) (h' : Related y z) : Related x z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := h'
  exact ⟨f.comp e,hf.compose he⟩

variable {I : Type}

def classes (u : I → ℂ) : Set (Set I) :=
  (fun i => {j | Related (u i) (u j)}) '' {i | ¬ QuadraticSlope (u i)}

theorem same_class_iff (u : I → ℂ) (i j : I) :
    {k | Related (u i) (u k)} = {k | Related (u j) (u k)} ↔ Related (u i) (u j) := by
  refine ⟨fun h => h.ge (Related.refl (u j)),fun h => ?_⟩
  exact Set.ext fun _ => ⟨fun k => h.symm.trans k,fun k => h.trans k⟩

private def fixed (x : ℂ) (h : 0 < x.im) : UpperCharts (AffineLine.model ∅) where
  patch _ := univ
  covers _ := mem_univ _
  openPatch _ t _ := (AffineLine.model ∅).near_of_forall t (fun _ => mem_univ _)
  change _ _ _ := 1
  id_change _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := mul_one _
  locallyConstant _ _ t _ _ := (AffineLine.model ∅).near_of_forall t (fun _ => rfl)
  det _ _ _ _ _ := Matrix.det_one
  value _ _ := x
  pos _ _ _ := h
  analytic _ _ _ _ _ := analyticAt_const
  mobius _ _ _ _ _ := by simp

theorem related_iff_filtration (hx : 0 < x.im) (hy : 0 < y.im) (hn : ¬ QuadraticSlope y) :
    Related x y ↔ ∀ T U, block T U ∈ lie (pointGroup 1 (Fin.append label label)
      (block (splitting x) (splitting y))) →
      T ∈ parabolicSpace label (splitting x) → U ∈ parabolicSpace label (splitting y) := by
  let A := fixed x hx
  let B := fixed y hy
  let t := AffineLine.of (F := ∅) 0 (by simp)
  have hb : B.variation.pointOrbitRank t ≠ 0 := mt (B.pointOrbitRank_zero_iff (B.covers t)).mp hn
  have hs := (polarized hx).basis
  have hr := (polarized hy).basis
  constructor
  · rintro ⟨e,he⟩ T U htu ht
    have h : Matches e.l (A.value t t) (B.value t t) := he
    have hh := relations A B t h.orbit_eq.le hb
    have hv : coordinated ((A.variation.directSum B.variation rfl).pointLieSpace t)
        (splitting x) (splitting y) (unrot (splitting x) T) (unrot (splitting y) U) := by
      rw [coordinated,rot_unrot hs,rot_unrot hr]
      exact htu
    exact (lower_iff hr _).mpr (hh.lower hv ((lower_iff hs _).mp ht))
  intro h
  have hk : A.variation.rightAxis B.variation rfl t ≤ parabolicSpace B.variation.label (B.variation.H t t) := by
    intro U hu
    exact h 0 U ((A.variation.mem_rightAxis B.variation rfl t U).mp hu) (parabolicSpace _ _).zero_mem
  have he := A.variation.directSum_point_increment B.variation rfl t
  rw [Filtered.rank_eq_zero_of_le hk,sub_eq_zero] at he
  exact match_of_equal_rank (A.covers t) (B.covers t) he.le hb

end
end ZilberPink.Legendre.Factors
