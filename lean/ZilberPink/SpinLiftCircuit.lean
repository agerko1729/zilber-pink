import ZilberPink.ScottPlaces
import ZilberPink.MultisectionKernel

/-!
# Removing one letter from a generating circuit
-/

namespace ZilberPink.Scott
open Set

theorem Circuit.closure_except {G : Type} [Group G] {n : ℕ} {a : Fin n → G}
    (c : Circuit a) (k : Fin n) : Subgroup.closure (a '' {i | i ≠ k}) = ⊤ := by
  let H := Subgroup.closure (a '' {i | i ≠ k})
  have hm (i : Fin n) (hi : i ≠ k) : a i ∈ H := Subgroup.subset_closure ⟨i,hi,rfl⟩
  have hf (i : Fin n) (hi : i ≠ k) : c.stops i.castSucc ∈ H ↔ c.stops i.succ ∈ H := by
    rcases c.step i with h|h
    · rw [h,H.mul_mem_cancel_right (hm i hi)]
    rw [h,H.mul_mem_cancel_right (hm i hi)]
  have hb (i : Fin (n+1)) : i.val ≤ k.val → c.stops i ∈ H := by
    refine Fin.induction ?_ (fun j ih h => ?_) i
    · exact fun _ => c.start.symm ▸ H.one_mem
    exact (hf j (by intro h';subst j;simp at h)).mp (ih (by simpa using Nat.le_of_succ_le h))
  have ha (i : Fin (n+1)) : k.val < i.val → c.stops i ∈ H := by
    refine Fin.reverseInduction ?_ (fun j ih h => ?_) i
    · exact fun _ => c.finish.symm ▸ H.one_mem
    exact (hf j (by intro h';subst j;simp at h)).mpr (ih (by exact Nat.lt_succ_of_lt h))
  apply top_unique
  rw [←c.generates]
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨i,rfl⟩
  exact (le_or_gt i.val k.val).elim (hb i) (ha i)

end ZilberPink.Scott

namespace ZilberPink.Coordinates.Variation
open RiemannCover.Inertia AffineLine Set

theorem closure_meridians_except {r n : ℕ} {P : Finset ℂ} (V : Variation (model P) r)
    {x : Space P} (c : MeridianCircuit (planePoint x) n) (k : Fin n) :
    Subgroup.closure ((V.loopChange x ∘ circuitLoop c) '' {i | i ≠ k}) = V.monodromyGroup x := by
  rw [image_comp,←MonoidHom.map_closure,(modelCircuit c).closure_except k,V.loopChange_top]

end ZilberPink.Coordinates.Variation
