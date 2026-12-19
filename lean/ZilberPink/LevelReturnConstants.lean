import ZilberPink.OrbitComponentField
import ZilberPink.RiemannFieldModel
import ZilberPink.GaloisPacketField

/-!
# The coefficient field of an arithmetic curve covering
-/

namespace ZilberPink.LevelReturn

open Set Function Filter Trace RiemannCover
open scoped Topology
noncomputable section
open GaloisPacket Separation SheetReturns MvPolynomial

def embedded (E : SubfieldQ) : CoeffField := E.map (algebraicClosure ℚ ℂ).val

theorem mem_embedded (E : SubfieldQ) (x : ℂ) : x ∈ embedded E ↔ InField E x := Iff.rfl

theorem finrank_embedded (E : SubfieldQ) : Module.finrank ℚ (embedded E) = Module.finrank ℚ E :=
  (E.equivMap (algebraicClosure ℚ ℂ).val).toLinearEquiv.finrank_eq.symm

instance (E : SubfieldQ) [FiniteDimensional ℚ E] : NumberField (embedded E) := by
  haveI : FiniteDimensional ℚ (embedded E) := (E.equivMap (algebraicClosure ℚ ℂ).val).toLinearEquiv.finiteDimensional
  exact NumberField.of_module_finite ℚ _

theorem arithmetic_of_defined {P : Finset ℂ} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω]
    {x : PathCover.punctured P} {u : M.layer x} {E : SubfieldQ}
    (h : Model.Defined E u) (hp : ∀ a ∈ P, InField E a) : ArithmeticPiece (embedded E) M.F.affine := by
  obtain ⟨_,F,hF,he⟩ := h
  let J := embedded E
  let A : P → J := fun a => ⟨a.val,hp _ a.property⟩
  let f : MvPolynomial (Fin (n+1)) J := ∏ a, (X 0 - C (A a))
  have hf (v : Coordinates.Vec (n+1)) : eval₂ (algebraMap J ℂ) v f ≠ 0 ↔ v 0 ∈ PathCover.punctured P := by
    simp only [f,eval₂_prod,eval₂_sub,eval₂_X,eval₂_C,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies,sub_ne_zero]
    change (∀ a : P, v 0 ≠ a.val) ↔ v 0 ∉ P
    exact ⟨fun h hv => h ⟨_,hv⟩ rfl,fun h a he => h (he.symm ▸ a.property)⟩
  choose q hq using fun p : F => Precision.Locus.descends_of_coeff (E:=J) (hF _ p.property)
  apply ArithmeticPiece.of_families q (fun _ : Unit => f)
  intro v
  have hv : v ∈ M.F.affine ↔ v ∈ range M.F.pos :=
    ⟨fun h => M.F.realized ⟨v,h⟩,by rintro ⟨t,rfl⟩; exact M.F.pos_mem t⟩
  rw [hv,he]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨fun i => by rw [← eval_map,hq]; exact h' _ i.property,(),(hf v).mpr h⟩
  rintro ⟨h,_,h'⟩
  refine ⟨(hf v).mp h',fun p hp => ?_⟩
  simpa only [← eval_map,hq] using h ⟨p,hp⟩

end
end ZilberPink.LevelReturn
