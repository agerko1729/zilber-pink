import ZilberPink.ABATorus
import ZilberPink.MLCoefficients

/-!
# A finite-index geometric subgroup dense in the generic group

Under full infinitesimal monodromy this holds in each
reference lattice of the smooth irreducible base. The
reference point itself need not have the generic group.
-/

namespace ZilberPink.Coordinates.Variation

open Set MatrixWords
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)

def genericLoops : Subgroup (RationalChange r) := V.integralGenericGroup hs z ⊓ V.monodromyGroup z

theorem genericLoops_index : (V.genericLoops hs z).relIndex (V.monodromyGroup z) ≠ 0 := by
  rw [genericLoops,Subgroup.inf_relIndex_right]
  exact V.integralGenericGroup_relIndex_monodromy hs z

def integralLoops : V.genericLoops hs z →* Matrix (Fin r) (Fin r) ℤ :=
  (V.exists_integral_monodromy_matrices z).choose.comp (Subgroup.inclusion inf_le_right)

theorem integralLoops_cast (g : V.genericLoops hs z) :
    (V.integralLoops hs z g).map (Int.castRingHom ℂ) = g.val.l :=
  (V.exists_integral_monodromy_matrices z).choose_spec ⟨g.val,g.property.2⟩

variable {V hs z} (h : V.FullMonodromyLie hs z)

include h in
theorem FullMonodromyLie.generic_le_finite {Γ : Subgroup (RationalChange r)}
    (hi : Γ.relIndex (V.monodromyGroup z) ≠ 0) : V.genericGroup z ⊆ matrixClosure Γ := by
  letI := M.pathConnected_points
  obtain ⟨x,_,hm⟩ := (V.group_isGreatest (whole X)).1
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let B := (V.transportedFrame γ).val
  have he : V.genericGroup z = pointGroup V.weight V.label B :=
    (V.genericGroup_eq_transport hs hm γ).trans
      ((V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
  rw [he]
  apply (rational_matrixClosure Γ).pointGroup_subset_of_lie (V.polarized_transportedFrame γ).basis
  rw [← he]
  have hl := lie_matrixClosure_subset (rational_matrixClosure Γ) hi (fun e he => mem_matrixClosure Γ he.1)
  exact fun _ hx => hl (h.ge hx)

include h in
theorem FullMonodromyLie.genericLoops_dense (x : X) : matrixClosure (V.genericLoops hs x) = V.genericGroup x :=
  Subset.antisymm (matrixClosure_le _ (V.rational_genericGroup hs x) (fun _ he => he.1.2))
    ((h.at_point x).generic_le_finite (V.genericLoops_index hs x))

include h in
theorem FullMonodromyLie.integralLoops_dense (x : X) :
    frameClosure (range (fun g => (V.integralLoops hs x g).map (Int.castRingHom ℂ))) = V.genericGroup x := by
  rw [← h.genericLoops_dense x]
  unfold matrixClosure
  congr 1
  ext T
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.val,g.property,(V.integralLoops_cast hs x g).symm⟩
  rintro ⟨g,hg,rfl⟩
  exact ⟨⟨g,hg⟩,V.integralLoops_cast hs x _⟩

end
end ZilberPink.Coordinates.Variation
