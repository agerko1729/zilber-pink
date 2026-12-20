import ZilberPink.PointedLoopValues

/-!
# Finitely many actual integral monodromy representations in a fixed marking

The marking is normalized by prescribing its positive Hodge metric.
With fixed rank and weight, no fullness assumption is needed.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set
noncomputable section
variable (A : ModelObj) (r : ℕ) (w : ℤ) (z : A.X) (H : Mat r)

theorem finite_based_piMatrices : ((fun V => V.piMatrices (A.M.point z)) '' A.basedMetric r w z H).Finite := by
  obtain ⟨S,hS,hs⟩ := A.M.finite_alphabet A.smooth (A.M.point z)
  letI := hS.to_subtype
  let g := fun (f : FundamentalGroup A.M.Points (A.M.point z) →* Mat r) (a : S) => f a.val
  have hi : Function.Injective g := by
    intro f k h
    apply MonoidHom.ext
    intro a
    have ha : a ∈ Submonoid.closure S := by rw [hs]; trivial
    induction ha using Submonoid.closure_induction with
    | mem a ha => exact congrFun h ⟨a,ha⟩
    | one => rw [map_one,map_one]
    | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  let T := fun a : FundamentalGroup A.M.Points (A.M.point z) =>
    (fun V => V.piMatrices (A.M.point z) a) '' A.basedMetric r w z H
  have hT (a) : (T a).Finite := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    change FundamentalGroup.fromPath (.mk γ) = a at hγ
    subst a
    apply ((A.finite_based_changes r w z H γ).image RationalChange.l).subset
    rintro _ ⟨V,hV,rfl⟩
    exact ⟨_,⟨V,hV,rfl⟩,rfl⟩
  apply ((Set.Finite.pi' (fun a : S => hT a.val)).preimage hi.injOn).subset
  rintro _ ⟨V,hV,rfl⟩ a
  exact ⟨V,hV,rfl⟩

end
end ZilberPink.Coordinates.ModelObj
