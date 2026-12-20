import ZilberPink.PointedLoopHeight
import ZilberPink.PointedLoopFinite

/-!
# Finitely many intrinsic point height functions on a fixed base
-/

namespace ZilberPink.Coordinates.ModelObj

open Set
noncomputable section
variable (A : ModelObj) (z : A.X) (r : ℕ) (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
  (F : Mat r)

def fullAtFrame : Set (Variation A.M r) :=
  {V | V.weight = w ∧ V.FullMonodromyLie A.smooth z ∧ V.label = a ∧ V.Q z = Q ∧ V.H z z = F}

def pointHeights {r : ℕ} (V : Variation A.M r) (x : A.X) : ℕ := V.intrinsicHeight (A.M.pointsOf (fun _ => x) 0)

theorem finite_pointHeights : (A.pointHeights '' A.fullAtFrame z r w a Q F).Finite := by
  let S := A.fullAtFrame z r w a Q F
  let g := fun V : Variation A.M r => V.piMatrices (A.M.point z)
  have hs : S ⊆ A.basedMetric r w z (weilForm w a Q F) := by
    rintro V ⟨hv,_,ha,hq,hf⟩
    exact ⟨hv,by rw [hv,ha,hq,hf]⟩
  have ht : (g '' S).Finite := (A.finite_based_piMatrices r w z _).subset (image_mono hs)
  letI := ht.to_subtype
  choose W hW he using (show ∀ y : g '' S, ∃ W ∈ S, g W = y.val from fun y => y.property)
  apply (finite_range (fun y => A.pointHeights (W y))).subset
  rintro _ ⟨V,hV,rfl⟩
  let y : g '' S := ⟨g V,mem_image_of_mem _ hV⟩
  obtain ⟨hw,hu,ha,hq,_⟩ := hW y
  obtain ⟨hv,hv',ha',hq',_⟩ := hV
  exact ⟨y,funext fun x => Variation.intrinsicHeight_point_eq_of_loops hu hv' (hw.trans hv.symm)
    (ha.trans ha'.symm) (hq.trans hq'.symm) (he y) x⟩

end
end ZilberPink.Coordinates.ModelObj
