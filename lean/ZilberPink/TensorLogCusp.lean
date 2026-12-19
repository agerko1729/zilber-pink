import ZilberPink.TensorLogAction

/-!
# The original and tensor pencils can use the same powered coordinates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix NormedSpace JointCusp Twist

variable {X : Type} [TopologicalSpace X] {n k d r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {f : Vec k × Vec d → X}

theorem Variation.PowerCusp.same_tensor_pencil (P : V.PowerCusp f) (p q : ℕ) :
    ∃ J : Fin k → Mat (size r p q V.weight), Logs J ∧
      Pencils 0 (tag p q V.weight V.label) (liftRep p q V.weight (V.Q P.center))
        (rep p q V.weight ∘ P.H) (fun i => exp (J i)) ∧
      ∀ z, rep p q V.weight (action P.N z) = action J z := by
  let W := V.tensorVariation p q
  choose γ hγ using V.monodromy_of_pencil P.pencils P.transport
  let e := fun i => W.transportChange (γ i)
  have he (i) : (e i).l = rep p q V.weight (exp (P.N i)) := by
    rw [show (e i).l = _ from V.tensor_transport p q (γ i),hγ]
  have h := P.pencils.tensor p q
  have h' : Pencils 0 (tag p q V.weight V.label) (liftRep p q V.weight (V.Q P.center))
      (rep p q V.weight ∘ P.H) (fun i => (e i).l) := by simpa only [he,Function.comp_def] using h
  obtain ⟨J,hj,hl⟩ := Pencils.tensor_logs P.logs h' (fun i => W.transportChange_integral _) he
  exact ⟨J,hj,by simpa only [Function.comp_def,hl] using h,tensor_action P.logs hj hl⟩

end
end ZilberPink.Coordinates
