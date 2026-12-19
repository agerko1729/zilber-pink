import ZilberPink.RelativePuncturesVertical

/-!
# Loops based at arbitrary points of a punctured family

Every parameter with one good line admits transfer to arbitrary
base points by paths inside its fiber.
-/

namespace ZilberPink.PathCover.PolynomialOpen

open Set Coordinates

variable {d k : ℕ} {U : Set (Vec d)} {f : Polynomial (Poly (d+k))} (hm : f.Monic)

private theorem section_transfer {x y : base U k} (h : LoopExactAt (tubeProj U f) (tubeSection U hm x))
    (he : baseProj U x = baseProj U y) : LoopExactAt (tubeProj U f) (tubeSection U hm y) := by
  let v := PathConnectedSpace.somePath (HodgeSum.right x.val) (HodgeSum.right y.val)
  let q := ((Path.refl (baseProj U x)).prod v).map (basePair U).continuous
  have h₀ : x = basePair U (baseProj U x,HodgeSum.right x.val) := Subtype.ext (append_left_right _).symm
  have h₁ : y = basePair U (baseProj U x,HodgeSum.right y.val) := by
    rw [he]
    exact Subtype.ext (append_left_right _).symm
  refine h.transfer ((q.cast h₀ h₁).map (tubeSection U hm).continuous) ?_
  intro t
  exact Subtype.ext (HodgeSum.left_append _ _)

include hm in
theorem exact_tube (ho : IsOpen U) (hg : ∀ x ∈ U, ∃ w : Vec k, Fin.append x w ∈ good f) :
    LoopExact (tubeProj U f) := by
  intro y
  let b := tubeBase U f y
  obtain ⟨w,hw⟩ := hg (baseProj U b).val (baseProj U b).property
  let x := basePair U (baseProj U b,w)
  have he : baseProj U x = baseProj U b := Subtype.ext (HodgeSum.left_append _ _)
  have h := section_transfer hm (exact_at_section hm x ho hw) he
  letI := pathConnected_punctured (roots f b.val)
  have hz : y.val 0 ∈ punctured (roots f b.val) :=
    (mem_region hm).mp (by change Fin.cons (y.val 0) (Fin.tail y.val) ∈ region f; rw [Fin.cons_self_tail]; exact y.property.2)
  let z : punctured (roots f b.val) := ⟨y.val 0,hz⟩
  have hy : y = tubeFiber U hm b z := Subtype.ext (Fin.cons_self_tail _).symm
  let p := (PathConnectedSpace.somePath (fiberPoint hm b.val) z).map (tubeFiber U hm b).continuous
  exact h.transfer (p.cast rfl hy) (fun _ => rfl)

end ZilberPink.PathCover.PolynomialOpen
