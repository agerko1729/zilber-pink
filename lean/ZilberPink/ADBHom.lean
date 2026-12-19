import ZilberPink.ADBData

/-!
# Opposition on the Hom space

A map of weight at most k between two disk limits
loses a weight if its two Hodge shifts sum to more
than k. The shifts need only hold modulo lower weights.
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

theorem transfer {T : Mat r} {k p d b : ℤ} (h : T ∈ E.weight F k)
    (hf : T ∈ E.filt F p ⊔ E.weight F (k-1)) {v : Vec r} (hv : lifts E.D a E.L d b v) :
    T.mulVec v ∈ stepSpace a F.L (b+p) ⊔ F.D.level (d+k-1) := by
  let U := stepSpace a F.L (b+p) ⊔ F.D.level (d+k-1)
  obtain ⟨x,hx,hd,he⟩ := hv
  have hh := (E.D.mem_level _ _).mpr hd
  have h₁ : T.mulVec x ∈ U := by
    obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp hf
    rw [add_mulVec]
    exact U.add_mem (Submodule.mem_sup_left (hA _ hx))
      (Submodule.mem_sup_right (F.D.level_mono (by omega) (hB _ hh)))
  have h₂ : T.mulVec (x-v) ∈ U := by
    rw [← he]
    exact Submodule.mem_sup_right (F.D.level_mono (by omega) (h _ (E.sub_project hh)))
  simpa only [mulVec_sub,sub_sub_cancel] using U.sub_mem h₁ h₂

theorem opposed_lift {T : Mat r} {k p q : ℤ} (h : T ∈ E.weight F k)
    (hf : T ∈ E.filt F p ⊔ E.weight F (k-1)) (hg : T.map (starRingEnd ℂ) ∈ E.filt F q ⊔ E.weight F (k-1))
    (hi : k < p+q) {d b : ℤ} {t : Vec r} (hu : lifts E.D a E.L d b t)
    (hu' : lifts E.D a E.L d (w+d-b) (star t)) : T.mulVec t ∈ F.D.level (d+k-1) := by
  have hd : t ∈ E.D.level d := by
    obtain ⟨x,_,_,rfl⟩ := hu
    exact E.project_level d x
  have hh := E.transfer F (E.weight_star F h) hg hu'
  rw [← star_map] at hh
  apply F.rel.prev F.D (L := F.L) (p := b+p) (q := w+d-b+q) F.flag.leading (h d hd)
    (E.transfer F h hf hu) hh
  omega

theorem opposed {T : Mat r} {k p q : ℤ} (h : T ∈ E.weight F k)
    (hf : T ∈ E.filt F p ⊔ E.weight F (k-1)) (hg : T.map (starRingEnd ℂ) ∈ E.filt F q ⊔ E.weight F (k-1))
    (hi : k < p+q) : T ∈ E.weight F (k-1) := by
  intro d v hv
  let U := (F.D.level (d+k-1)).comap T.mulVecLin
  have huv (s : Vec r) : s ∈ U ↔ T.mulVec s ∈ F.D.level (d+k-1) := by
    unfold U
    rw [Submodule.mem_comap,Matrix.mulVecLin_apply]
  have ht (b : ℤ) (t : Vec r) (hu : lifts E.D a E.L d b t)
      (hu' : lifts E.D a E.L d (w+d-b) (star t)) : t ∈ U := by
    rw [huv]
    exact E.opposed_lift F h hf hg hi hu hu'
  have hp : (E.D.project d).mulVec v ∈ U := E.rel.spans E.D E.flag d U ht v
  have hh : v - (E.D.project d).mulVec v ∈ U := (huv _).mpr <| F.D.level_mono (show d-1+k ≤ d+k-1 by omega) (h _ (E.sub_project hv))
  have he := U.add_mem hh hp
  rw [sub_add_cancel,huv] at he
  exact F.D.level_mono (show d+k-1 ≤ d+(k-1) by omega) he

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
