import ZilberPink.MTVariationQuotient
import ZilberPink.WeilTransport

/-!
# Composition of local Hodge quotients

The two local presentations may use different markings of the middle
variation. Local constancy supplies one intervening matrix on a
neighborhood of the center.
-/

namespace ZilberPink.Coordinates

variable {r s t : ℕ} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ} {c : Fin t → ℤ}
  {B : Mat r} {C : Mat s} {D : Mat t}

namespace MTQuotient

noncomputable def comp (Q : MTQuotient s t) (P : MTQuotient r s) : MTQuotient r t where
  q := Q.q * P.q
  sectionMap := P.sectionMap * Q.sectionMap
  right_inv := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc P.q, P.right_inv, Matrix.one_mul, Q.right_inv]
  rational_q σ := by rw [Matrix.map_mul, P.rational_q, Q.rational_q]
  rational_section σ := by rw [Matrix.map_mul, P.rational_section, Q.rational_section]

theorem Compatible.comp {Q : MTQuotient s t} {P : MTQuotient r s}
    (hQ : Q.Compatible w b C c D) (hP : P.Compatible w a B b C) :
    (Q.comp P).Compatible w a B c D := by
  intro z hz
  change Q.q * P.q * _ = _ * (Q.q * P.q)
  rw [Matrix.mul_assoc, hP z hz, ← Matrix.mul_assoc, hQ z hz, Matrix.mul_assoc]

noncomputable def ofChange (e : RationalChange r) : MTQuotient r r where
  q := e.l
  sectionMap := e.v
  right_inv := e.lv
  rational_q σ := by
    ext i j
    obtain ⟨q, hq⟩ := e.l_rat i j
    simp [← hq]
  rational_section σ := by
    ext i j
    obtain ⟨q, hq⟩ := e.v_rat i j
    simp [← hq]

end MTQuotient

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {U : Variation M t} {i j x : X}

theorem near_chartQuotient_transition (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    M.Near x (V.ChartQuotient V j i (MTQuotient.ofChange (V.transition hi hj))) := by
  apply ((V.openPatch i x hi).and ((V.openPatch j x hj).and (V.locallyConstant i j x hi hj))).mono
  rintro y ⟨hyi, hyj, he⟩
  let e := V.transition hyi hyj
  have eq : e = V.transition hi hj :=
    RationalChange.eq_of_left_eq (congrArg (fun A => A.map (Int.castRingHom ℂ)) he)
  have hc : e.l.map (starRingEnd ℂ) = e.l := by
    ext k l
    obtain ⟨q, hq⟩ := e.l_rat k l
    simp [← hq]
  rw [← eq]
  have hB := V.polarized _ _ hyj
  have hC := V.polarized _ _ hyi
  exact ⟨hyj, hyi, fun z _ => (intertwine_torusOperator hB hC hc
    (e.step_image hB.basis hC.basis (V.compatibility _ _ _ hyi hyj)) z).symm⟩

theorem LocalHodgeQuotient.refl (V : Variation M r) : V.LocalHodgeQuotient V :=
  ⟨rfl, fun x => ⟨x, x, _, near_chartQuotient_transition (V.covers x) (V.covers x)⟩⟩

theorem LocalHodgeQuotient.trans (h : V.LocalHodgeQuotient W) (k : W.LocalHodgeQuotient U) :
    V.LocalHodgeQuotient U := by
  refine ⟨h.1.trans k.1, fun x => ?_⟩
  obtain ⟨i, j, P, hP⟩ := h.2 x
  obtain ⟨l, m, Q, hQ⟩ := k.2 x
  let E := MTQuotient.ofChange (W.transition hQ.self.1 hP.self.2.1)
  have hE : M.Near x (W.ChartQuotient W j l E) :=
    near_chartQuotient_transition hQ.self.1 hP.self.2.1
  refine ⟨i, m, Q.comp (E.comp P), (hP.and (hE.and hQ)).mono ?_⟩
  rintro y ⟨hp, he, hq⟩
  refine ⟨hp.1, hq.2.1, ?_⟩
  have ht := hp.2.2
  rw [h.1] at ht ⊢
  exact hq.2.2.comp (he.2.2.comp ht)

end Variation
end ZilberPink.Coordinates
