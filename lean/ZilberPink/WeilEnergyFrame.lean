import ZilberPink.ACBFlat
import ZilberPink.WeilTransport
import ZilberPink.YHFrame
import ZilberPink.ZNMap

/-!
# The Weil metric on based path classes

Reverse transport expresses the splitting in the reference lattice.
Its Weil form is the pullback of the endpoint metric by forward
transport. Deck changes act by congruence.
-/

namespace ZilberPink.Coordinates.Variation

open Matrix Energy Hermitian PathCover Filter Set Function
open scoped Matrix.Norms.Elementwise Topology ComplexOrder

noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x : X}

def weilFrame (q : Total (M.point x)) : Mat r :=
  (V.backChange q).l * V.H (M.value q.proj) (M.value q.proj)

theorem polarized_weilFrame (q : Total (M.point x)) :
    Polarized V.weight V.label (V.Q x) (V.weilFrame q) := by
  obtain ⟨γ,hγ⟩ := V.backChange_reached q
  rw [weilFrame,← hγ]
  exact V.polarized_in_marking γ (V.covers _)

def weilValue (q : Total (M.point x)) : Mat r := weilForm V.weight V.label (V.Q x) (V.weilFrame q)

theorem weilValue_pos (q : Total (M.point x)) : (V.weilValue q).PosDef :=
  weil_posDef (V.polarized_weilFrame q)

theorem weilValue_eq (q : Total (M.point x)) :
    V.weilValue q = pull (V.arcChange (Homeomorph.refl M.Points) q.path).l
      (weilForm V.weight V.label (V.Q (M.value q.proj)) (V.H (M.value q.proj) (M.value q.proj))) := by
  let T := V.arcChange (Homeomorph.refl M.Points) q.path
  let y := M.value q.proj
  obtain ⟨γ,hγ⟩ := V.backChange_reached q
  have ht : V.transportChange γ.symm = T := by rw [transportChange_symm,hγ,backChange,inv_inv]
  have hreal : T.lᴴ = T.l.transpose := by
    ext i j
    obtain ⟨a,ha⟩ := T.l_rat j i
    change star (T.l j i) = T.l j i
    simp [← ha]
  have he : T.lᴴ * ((V.Q y).map (algebraMap ℚ ℂ)).transpose * T.l = ((V.Q x).map (algebraMap ℚ ℂ)).transpose := by
    have h := (pairing_isometry_iff (V.Q y) (V.Q x) _).mp (V.transportChange_isometry γ.symm)
    rw [ht] at h
    rw [hreal,mul_assoc]
    simpa only [transpose_mul,transpose_transpose] using congrArg Matrix.transpose h
  change weilForm V.weight V.label (V.Q x) (T.v * V.H y y) =
    T.lᴴ * weilForm V.weight V.label (V.Q y) (V.H y y) * T.l
  have hv : T.v⁻¹ = T.l := Matrix.inv_eq_right_inv T.vl
  simp only [weilForm,torusOperator,Matrix.mul_inv_rev,hv,← he,mul_assoc]
  rw [← mul_assoc T.l,T.lv,one_mul]

theorem weilValue_deck (a : FundamentalGroup M.Points (M.point x)) (q : Total (M.point x)) :
    V.weilValue (deck a q) = pull (V.piMatrices (M.point x) a) (V.weilValue q) := by
  have h : V.loopMatrices (Homeomorph.refl _) (M.point x) a = V.piMatrices (M.point x) a := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
    subst a
    rfl
  rw [weilValue_eq,arcChange_deck,h,← pull_mul,V.weilValue_eq q]
  rfl

theorem horizontal_weilFrame {L : ℂ → Total (M.point x)} {z : ℂ} (hc : ContinuousAt L z)
    (ha : M.HolomorphicCurveAt (fun t => M.value (L t).proj) z) :
    PuncturedLine.HorizontalAt V.weight V.label (V.Q x) (V.weilFrame ∘ L) z :=
  V.horizontalAt_of_flatAt (V.flatAt_of_lift hc (.of_forall fun _ => ⟨rfl,rfl⟩)) ha

end
end ZilberPink.Coordinates.Variation
