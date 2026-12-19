import ZilberPink.LevelReturnBudget
import ZilberPink.LevelReturnProjection
import ZilberPink.LevelReturnPull

/-!
# Fine arithmetic packets for pullbacks of level coverings

The field containing the moving equations and the admissible
level size are chosen before the covering. The covering degree
is absorbed in the final inequality.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns Set
variable {m : ℕ} {V : Set (Vec m)} {E : CoeffField} (N : MaximalSystem L u x) (ι : Fin m → Fin n)

def LevelPackets (a : ℕ) (j : Fin (dimension N.s) ↪ Fin n) (κ ε : ℝ) (f : JetRing n)
    (J : CoeffField) {π : Fin m → Fin q} {b : ℕ} (C : CoordinateCover π b) : Prop :=
  ∃ (hV : MapsTo (fun v => v ∘ ι) ((N.chart a).regularOpen f) C.base),
    let D := C.pullCoords hV
    let U := ball (x a ∘ j) (fineRadius u κ a)
    ∀ F : N.FineSheet a j (fineRadius u κ a), ∃ hb : MapsTo F.lift U D.base,
      (∀ i t : F.labels D hb, Joined (F.atCenter hb i) (F.atCenter hb t) → t ∈ F.arithmeticLabels hb J i) ∧
      ∀ (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 → ∀ i₀ : F.labels D hb,
        F.LevelSaving hb J (U ∩ principal p) (fineScale u ε a) ((fineScale u κ a)^(1-ε)) i₀

theorem fine_level_packets [NumberField E] (hV : ArithmeticPiece E V)
    (hx : ∀ᶠ a in (L : Filter ℕ), x a ∘ ι ∈ V)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x)
    (ha : dimension N.s ≤ 1 ∨ Adelic.RationalSpecialization) :
    ∃ (f : JetRing n) (j : Fin (dimension N.s) ↪ Fin n), (∀ e, f.coeff e ∈ E) ∧
      IndependentResidue L u g (fun a => x a ∘ j) ∧
      ∀ κ > g, ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ᶠ a in (L : Filter ℕ),
        Nonempty (N.FineSheet a j (fineRadius u κ a)) ∧
        ∃ (B : CoeffField) (_ : NumberField B), Gaussian.field ≤ B ∧ E ≤ B ∧
          (Module.finrank ℚ B:ℝ) ≤ fineScale u γ a ∧
          ∀ (J : CoeffField) [NumberField J], (Module.finrank ℚ J:ℝ) ≤ fineScale u γ a →
            ∀ (q b : ℕ) (π : Fin m → Fin q) (C : CoordinateCover π b), C.base = V →
              ArithmeticPiece J C.total → (b:ℝ) ≤ fineScale u γ a → N.LevelPackets ι a j κ ε f (B ⊔ J) C := by
  obtain ⟨f,hf,hlow,hproj⟩ := hV.projection N hu.2 ι hx
  obtain ⟨j,hj,h⟩ := N.exists_componentBudget hu hm hg
  obtain ⟨l,hl,hfield⟩ := N.exists_regular_field hu.2
  refine ⟨f,j,hf,hj,fun κ hk => ?_⟩
  obtain ⟨ε,δ,he,hd,h⟩ := h κ hk
  let γ := min (δ/2) (κ*(ε/2))
  have hγ : 0 < γ := lt_min (half_pos hd) (mul_pos (hu.1.trans_lt hk) (half_pos he))
  have hmap := N.fine_subset_regularOpen (j:=j) hu hm hg hk hlow (hproj.mono fun _ h => h.1)
  have hdeg := (subpower_iff_rpow hu.2).mp (hl.mul (subpower_const hu.2 (Module.finrank ℚ E))) γ hγ
  refine ⟨ε/2,γ,half_pos he,hγ,?_⟩
  filter_upwards [h,hproj,hmap,hfield,hdeg,hu.2.eventually (eventually_ge_atTop 1)] with a h hv hm hf' hdeg hu
  obtain ⟨A,hA,hg,hl,hf'⟩ := hf'
  letI := hA
  let B := A ⊔ E
  letI : NumberField B := NumberField.of_module_finite ℚ _
  have hB : (Module.finrank ℚ B:ℝ) ≤ fineScale u γ a :=
    (Nat.cast_le.mpr ((IntermediateField.finrank_sup_le A E).trans (Nat.mul_le_mul_right _ hl))).trans hdeg
  refine ⟨h.1,B,inferInstance,hg.trans le_sup_left,le_sup_right,hB,?_⟩
  intro J hJ hdeg q b π C hC hc hb
  letI := hJ
  let K := B ⊔ J
  letI : NumberField K := NumberField.of_module_finite ℚ _
  have hA : A ≤ K := (le_sup_left : A ≤ B).trans le_sup_left
  have hE : E ≤ K := (le_sup_right : E ≤ B).trans le_sup_left
  have hK : (Module.finrank ℚ K:ℝ) ≤ fineScale u δ a := by
    have hu' : (1:ℝ) ≤ u a := Nat.one_le_cast.mpr hu
    calc
      _ ≤ (Module.finrank ℚ B:ℝ) * (Module.finrank ℚ J:ℝ) := by exact_mod_cast IntermediateField.finrank_sup_le B J
      _ ≤ fineScale u γ a * fineScale u γ a :=
        mul_le_mul hB hdeg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hB)
      _ = (u a:ℝ)^(γ+γ) := (Real.rpow_add (zero_lt_one.trans_le hu') _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hu' (by have : γ ≤ δ/2 := min_le_left ..; linarith)
  have hv : MapsTo (fun v => v ∘ ι) ((N.chart a).regularOpen f) C.base := hC.symm ▸ hv.2
  obtain ⟨hs,ho,hr⟩ := hf' K hA f (fun e => hE (hf e))
  let D := C.pullCoords hv
  have ht : ArithmeticPiece K D.total := CoordinateCover.arithmetic_pullCoords hs (hc.enlarge le_sup_right) ι
  haveI : PreconnectedSpace D.base := isPreconnected_iff_preconnectedSpace.mp ho
  have hd : ∀ y ∈ D.base, ∃ d, ComplexGerms.RegularAt D.base y d := fun y hy => ⟨_,hr y hy⟩
  refine ⟨hv,fun F => ?_⟩
  have hw : MapsTo F.lift (ball (x a ∘ j) (fineRadius u κ a)) D.base := hm h.1 _ le_rfl F
  refine ⟨hw,F.mem_of_joined hw ht hd,fun p hp i => ?_⟩
  apply F.absorb_level hw hu he (min_le_right ..) hb
  apply h.2 F _ K (hg.trans hA) hK _ b D hw ht hd (fun _ h => h.1) p hp i
  exact ha.imp_right fun h P _ => h.heightSampling K P _

end
end ZilberPink.Precision.Locus.MaximalSystem
